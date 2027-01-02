// Physically based Apple Liquid Glass shader pipeline in Metal Shading Language.
// Stages:
//   1. render_bg    : renders live dynamic wallpaper + refracted background typography (bg0)
//   2. blur_down1..4: 4-level 13-tap Dual Kawase frosted blur pyramid (L1..L4)
//   3. vs_main/fs_main: full-Retina physical Liquid Glass (squircle SDF, cubic smin fusion,
//      convex squircle bevel, Snell refraction, 5-band spectral dispersion, adaptive vibrancy,
//      dual Fresnel specular rim, caustic shadow, elevated refractive micro-glass + SF Pro UI)
#include <metal_stdlib>
using namespace metal;

constant uint BG_W = 960;
constant uint BG_H = 600;
constant uint L1_W = 480;
constant uint L1_H = 300;
constant uint L2_W = 240;
constant uint L2_H = 150;
constant uint L3_W = 120;
constant uint L3_H = 75;
constant uint L4_W = 60;
constant uint L4_H = 38;
constant uint ATLAS_SLOTS = 256;

struct Uniforms {
    float4 viewport;    // width, height, time, stage_cx
    float4 mouse;       // mx, my, light_x, light_y
    float4 optics0;     // ior, blur, dispersion, bevel
    float4 optics1;     // merge_k, scene, material, tab
    float4 meta;        // shape_count, bg_glyph_count, ripple_x, ripple_y
    float4 anim;        // ripple_t, inspector_anim, tab_x, play_anim
    float4 tab_rect;    // x, y, w, h
    float4 panel_rect;  // x, y, w, h
    float4 media_rect;  // x, y, w, h
    float4 toggles;     // merge_t, disp_t, motion_t, scrubber
    float4 sliders0;    // s0, s1, s2, s3
    float4 sliders1;    // s4, volume, dark_ink, reserved
    float4 pad0;
    float4 pad1;
    float4 pad2;
    float4 pad3;
};

struct Shape {
    float4 rect;   // cx, cy, hw, hh
    float4 geom;   // radius, bevel_scale, dome, group
    float4 style;  // kind, extra0, extra1, press
    float4 tint;   // r, g, b, a
};

struct Quad {
    float4 rect;   // cx, cy, w, h
    float4 col0;   // kind, r, g, b
    float4 col1;   // a, p0, p1, p2
};

struct BgGlyph {
    float4 box;    // x0, y0, size64, slot
    float4 color;  // r, g, b, a
};

// ---------------------------------------------------------------------------
// Signed Distance Primitives & C2 Cubic Smooth-Minimum
// ---------------------------------------------------------------------------

float sdRoundBox(float2 p, float2 b, float r) {
    r = clamp(r, 0.0f, min(b.x, b.y));
    float2 q = abs(p) - (b - r);
    return length(max(q, 0.0f)) + min(max(q.x, q.y), 0.0f) - r;
}

// Apple G2-continuous squircle / stadium capsule SDF.
float sdAppleBox(float2 p, float2 b, float r) {
    float minB = min(b.x, b.y);
    r = clamp(r, 0.0f, minB);
    if (r >= minB - 1.5f) {
        float2 q = abs(p) - (b - r);
        return length(max(q, 0.0f)) + min(max(q.x, q.y), 0.0f) - r;
    }
    float2 q = abs(p) - (b - r);
    float2 mq = max(q, 0.0f);
    const float n = 3.2f;
    float corner = pow(pow(mq.x, n) + pow(mq.y, n), 1.0f / n);
    return corner + min(max(q.x, q.y), 0.0f) - r;
}

float sdSegment(float2 p, float2 a, float2 b) {
    float2 pa = p - a, ba = b - a;
    float h = clamp(dot(pa, ba) / max(1e-6f, dot(ba, ba)), 0.0f, 1.0f);
    return length(pa - ba * h);
}

// Cubic polynomial smooth-min (C2 continuous so glass normals have zero seam).
float2 sminCubic(float a, float b, float k) {
    if (k <= 0.001f) return a < b ? float2(a, 0.0f) : float2(b, 1.0f);
    float h = max(k - abs(a - b), 0.0f) / k;
    float m = h * h * h * 0.5f;
    float s = m * k * (1.0f / 3.0f);
    return (a < b) ? float2(a - s, m) : float2(b - s, 1.0f - m);
}

// ---------------------------------------------------------------------------
// Crisp Analytic Vector Icons (SF Symbols style)
// ---------------------------------------------------------------------------

float iconSDF(float2 p, int id) {
    // p is in [-1, 1]^2
    if (id == 1) { // Sliders
        float l1 = sdSegment(p, float2(-0.62f, -0.38f), float2(0.62f, -0.38f)) - 0.055f;
        float l2 = sdSegment(p, float2(-0.62f,  0.00f), float2(0.62f,  0.00f)) - 0.055f;
        float l3 = sdSegment(p, float2(-0.62f,  0.38f), float2(0.62f,  0.38f)) - 0.055f;
        float k1 = length(p - float2(-0.18f, -0.38f)) - 0.145f;
        float k2 = length(p - float2( 0.26f,  0.00f)) - 0.145f;
        float k3 = length(p - float2(-0.08f,  0.38f)) - 0.145f;
        return min(min(l1, min(l2, l3)), min(k1, min(k2, k3)));
    }
    if (id == 2) { // Reset circular arrow (crisp SF Symbol style)
        float r = length(p);
        float ang = atan2(p.y, p.x);
        float arc = abs(r - 0.50f) - 0.08f;
        if (ang > -1.30f && ang < -0.25f) arc = 1.0f;
        float a1 = sdSegment(p, float2(0.14f, -0.52f), float2(0.46f, -0.46f)) - 0.075f;
        float a2 = sdSegment(p, float2(0.14f, -0.52f), float2(0.24f, -0.20f)) - 0.075f;
        return min(arc, min(a1, a2));
    }
    if (id == 3) { // Loupe / Lens (Tab 0)
        float ring = abs(length(p - float2(-0.10f, -0.10f)) - 0.42f) - 0.085f;
        float handle = sdSegment(p, float2(0.21f, 0.21f), float2(0.58f, 0.58f)) - 0.095f;
        float glint = length(p - float2(-0.24f, -0.24f)) - 0.07f;
        return min(min(ring, handle), glint);
    }
    if (id == 4) { // Merging Liquid Droplets (Tab 1)
        float d1 = length(p - float2(-0.28f,  0.06f)) - 0.34f;
        float d2 = length(p - float2( 0.28f, -0.06f)) - 0.28f;
        return sminCubic(d1, d2, 0.34f).x;
    }
    if (id == 5) { // Optical Prism / Sparkle (Tab 2)
        float2 q = p;
        float d = sdSegment(q, float2(0.0f, -0.56f), float2(0.54f, 0.42f));
        d = min(d, sdSegment(q, float2(0.54f, 0.42f), float2(-0.54f, 0.42f)));
        d = min(d, sdSegment(q, float2(-0.54f, 0.42f), float2(0.0f, -0.56f)));
        float ray1 = sdSegment(q, float2(-0.72f, 0.04f), float2(-0.24f, -0.06f));
        float ray2 = sdSegment(q, float2(0.22f, -0.04f), float2(0.72f, -0.18f));
        float ray3 = sdSegment(q, float2(0.24f, 0.06f), float2(0.72f, 0.14f));
        return min(d - 0.075f, min(ray1, min(ray2, ray3)) - 0.055f);
    }
    if (id == 6) { // Music Note (Tab 3)
        float h1 = length((p - float2(-0.28f, 0.38f)) * float2(0.85f, 1.15f)) - 0.19f;
        float h2 = length((p - float2( 0.28f, 0.26f)) * float2(0.85f, 1.15f)) - 0.19f;
        float s1 = sdSegment(p, float2(-0.14f, 0.34f), float2(-0.14f, -0.36f)) - 0.065f;
        float s2 = sdSegment(p, float2( 0.42f, 0.22f), float2( 0.42f, -0.48f)) - 0.065f;
        float bar = sdSegment(p, float2(-0.14f, -0.36f), float2(0.42f, -0.48f)) - 0.10f;
        return min(min(h1, h2), min(bar, min(s1, s2)));
    }
    if (id == 7) { // Play triangle
        float2 q = p - float2(0.06f, 0.0f);
        float d1 = q.x + 0.38f;
        float d2 = 0.52f * q.x + 0.85f * abs(q.y) - 0.34f;
        return max(-d1, d2) - 0.04f;
    }
    if (id == 8) { // Pause bars
        float b1 = sdRoundBox(p - float2(-0.22f, 0.0f), float2(0.11f, 0.42f), 0.06f);
        float b2 = sdRoundBox(p - float2( 0.22f, 0.0f), float2(0.11f, 0.42f), 0.06f);
        return min(b1, b2);
    }
    if (id == 9) { // Prev track
        float2 q1 = float2(-p.x, p.y) - float2(0.04f, 0.0f);
        float t1 = max(-(q1.x + 0.30f), 0.55f * q1.x + 0.84f * abs(q1.y) - 0.26f) - 0.03f;
        float bar = sdRoundBox(p - float2(-0.42f, 0.0f), float2(0.07f, 0.34f), 0.04f);
        return min(t1, bar);
    }
    if (id == 10) { // Next track
        float2 q1 = p - float2(0.04f, 0.0f);
        float t1 = max(-(q1.x + 0.30f), 0.55f * q1.x + 0.84f * abs(q1.y) - 0.26f) - 0.03f;
        float bar = sdRoundBox(p - float2(0.42f, 0.0f), float2(0.07f, 0.34f), 0.04f);
        return min(t1, bar);
    }
    if (id == 11) { // Speaker / Volume
        float box = sdRoundBox(p - float2(-0.36f, 0.0f), float2(0.18f, 0.18f), 0.05f);
        float cone = max(abs(p.y) - (0.18f + max(0.0f, p.x + 0.22f) * 0.82f), max(-0.22f - p.x, p.x - 0.04f));
        float w1 = max(abs(length(p - float2(0.08f, 0.0f)) - 0.26f) - 0.055f, -(p.x - 0.16f));
        float w2 = max(abs(length(p - float2(0.08f, 0.0f)) - 0.46f) - 0.055f, -(p.x - 0.24f));
        return min(min(box, cone), min(w1, w2));
    }
    return 1.0f;
}

// ---------------------------------------------------------------------------
// Glyph Atlas Bilinear Sampling
// ---------------------------------------------------------------------------

float sampleAtlas(device const float *atlas, float2 uv01, uint slot) {
    float2 p = clamp(uv01 * 64.0f - 0.5f, 0.0f, 62.99f);
    uint2 ij = uint2(p);
    float2 f = p - float2(ij);
    uint base = ATLAS_SLOTS + slot * 4096u + ij.y * 64u + ij.x;
    float a = mix(atlas[base], atlas[base + 1u], f.x);
    float b = mix(atlas[base + 64u], atlas[base + 65u], f.x);
    return mix(a, b, f.y);
}

// ---------------------------------------------------------------------------
// Four Rich Apple-Grade Live Wallpapers + Refracted Background Typography
// ---------------------------------------------------------------------------

float3 sceneTahoe(float2 pt, float2 uv, float t, float stageCx, bool showTiles) {
    // Rich macOS Tahoe alpine twilight & iridescent silk ribbons (balanced luminance for glass contrast)
    float3 skyTop = float3(0.045f, 0.115f, 0.345f);
    float3 skyMid = float3(0.080f, 0.380f, 0.720f);
    float3 skyLow = float3(0.135f, 0.600f, 0.720f);
    float3 col = mix(skyTop, skyMid, smoothstep(0.0f, 0.52f, uv.y));
    col = mix(col, skyLow, smoothstep(0.38f, 0.92f, uv.y));

    // Flowing luminous silk light ribbons (warm apricot, coral-rose, cyan, royal violet)
    float w1 = sin(uv.x * 3.8f + t * 0.28f + cos(uv.y * 2.6f - t * 0.18f));
    float w2 = cos(uv.x * 2.4f - uv.y * 3.1f + t * 0.22f);
    float band1 = exp(-pow((uv.y - 0.48f - 0.12f * w1), 2.0f) * 24.0f);
    float band2 = exp(-pow((uv.y - 0.64f + 0.11f * w2), 2.0f) * 20.0f);
    float band3 = exp(-pow((uv.y - 0.25f + 0.07f * sin(uv.x * 5.0f - t * 0.35f)), 2.0f) * 28.0f);

    col = mix(col, float3(0.95f, 0.44f, 0.28f), band1 * 0.68f);
    col = mix(col, float3(0.76f, 0.22f, 0.58f), band2 * 0.56f);
    col += float3(0.24f, 0.76f, 0.92f) * band3 * 0.30f;

    // Gentle sunlit horizon glow (keeps sky luminous without blowing out white glass text)
    float2 sunPos = float2(stageCx / 1280.0f - 0.14f, 0.45f);
    float sunD = length((uv - sunPos) * float2(1.55f, 1.0f));
    col += float3(0.96f, 0.66f, 0.38f) * exp(-sunD * sunD * 7.5f) * 0.30f;

    // Sculpted layered Tahoe alpine ridges & lake reflections
    float ridge1 = 0.67f + 0.055f * sin(uv.x * 5.2f + 0.6f) + 0.025f * sin(uv.x * 13.0f);
    float ridge2 = 0.75f + 0.040f * cos(uv.x * 4.1f - 0.4f) + 0.018f * sin(uv.x * 11.0f + 1.5f);
    float m1 = smoothstep(ridge1 - 0.004f, ridge1 + 0.004f, uv.y);
    float m2 = smoothstep(ridge2 - 0.004f, ridge2 + 0.004f, uv.y);
    float3 ridgeCol1 = mix(float3(0.09f, 0.18f, 0.40f), float3(0.26f, 0.18f, 0.45f), uv.x);
    float3 lakeCol = mix(float3(0.04f, 0.16f, 0.33f), float3(0.09f, 0.40f, 0.56f),
                         0.5f + 0.5f * sin(uv.x * 7.0f + t * 0.4f));
    lakeCol += float3(0.92f, 0.52f, 0.36f) * exp(-abs(uv.x - sunPos.x) * 4.8f) * 0.28f
             * (0.75f + 0.25f * sin(uv.y * 120.0f - t * 2.4f));
    col = mix(col, ridgeCol1, m1 * 0.80f);
    col = mix(col, lakeCol, m2 * 0.90f);

    // Three crisp vibrant Apple artwork badges behind the glass playground
    // (hidden on Media tab so the Now Playing card floats cleanly over the aurora lake)
    if (showTiles) {
        float2 c0 = float2(stageCx - 165.0f, 434.0f);
        float d0 = sdAppleBox(pt - c0, float2(62.0f, 62.0f), 18.0f);
        if (d0 < 1.5f) {
            float2 lp = (pt - c0) / 62.0f;
            float3 tile = mix(float3(1.00f, 0.26f, 0.34f), float3(1.00f, 0.72f, 0.16f), lp.y * 0.5f + 0.5f);
            float sun = smoothstep(0.46f, 0.43f, length(lp - float2(0.0f, -0.06f)));
            tile = mix(tile, float3(1.00f, 0.96f, 0.86f), sun * 0.90f);
            col = mix(col, tile, 1.0f - smoothstep(-1.0f, 1.0f, d0));
        }

        float2 c1 = float2(stageCx, 434.0f);
        float d1 = sdAppleBox(pt - c1, float2(62.0f, 62.0f), 18.0f);
        if (d1 < 1.5f) {
            float2 lp = (pt - c1) / 62.0f;
            float3 tile = mix(float3(0.05f, 0.46f, 1.00f), float3(0.12f, 0.88f, 0.76f), lp.x * 0.5f + 0.5f);
            float ring = smoothstep(0.10f, 0.06f, abs(length(lp) - 0.44f));
            float dotC = smoothstep(0.20f, 0.16f, length(lp));
            tile = mix(tile, float3(1.0f), max(ring * 0.92f, dotC * 0.96f));
            col = mix(col, tile, 1.0f - smoothstep(-1.0f, 1.0f, d1));
        }

        float2 c2 = float2(stageCx + 165.0f, 434.0f);
        float d2 = sdAppleBox(pt - c2, float2(62.0f, 62.0f), 18.0f);
        if (d2 < 1.5f) {
            float2 lp = (pt - c2) / 62.0f;
            float3 tile = mix(float3(0.42f, 0.18f, 0.96f), float3(0.98f, 0.22f, 0.64f), (lp.x + lp.y) * 0.35f + 0.5f);
            float bars = smoothstep(0.08f, 0.04f, abs(fract((lp.x + lp.y) * 2.5f) - 0.5f) - 0.12f);
            tile = mix(tile, float3(1.0f, 0.92f, 1.0f), bars * 0.34f);
            col = mix(col, tile, 1.0f - smoothstep(-1.0f, 1.0f, d2));
        }
    }

    return col;
}

float3 sceneStudio(float2 pt, float2 uv, float t, float stageCx) {
    // Bright Apple Editorial Studio (Light Mode)
    float3 col = mix(float3(0.965f, 0.972f, 0.988f), float3(0.885f, 0.912f, 0.958f), uv.y);

    // Delicate architectural hairline grid (reveals every degree of refraction!)
    float gx = abs(fract(pt.x / 48.0f + 0.5f) - 0.5f) * 48.0f;
    float gy = abs(fract(pt.y / 48.0f + 0.5f) - 0.5f) * 48.0f;
    float line = 1.0f - smoothstep(0.45f, 1.25f, min(gx, gy));
    col = mix(col, float3(0.75f, 0.80f, 0.89f), line * 0.55f);

    // Sculpted vibrant Pantone gallery ribbons & geometric spheres
    float waveA = sin(uv.x * 4.5f + t * 0.32f) * 0.10f;
    float r1 = smoothstep(0.11f, 0.095f, abs(uv.y - 0.56f - waveA));
    col = mix(col, mix(float3(0.14f, 0.42f, 1.00f), float3(0.00f, 0.82f, 0.88f), uv.x), r1 * 0.92f);

    float waveB = cos(uv.x * 3.6f - t * 0.28f) * 0.09f;
    float r2 = smoothstep(0.075f, 0.062f, abs(uv.y - 0.64f + waveB));
    col = mix(col, mix(float3(1.00f, 0.34f, 0.20f), float3(1.00f, 0.72f, 0.08f), uv.x), r2 * 0.94f);

    // Crisp studio color discs right behind the hero glass area
    float dA = length(pt - float2(stageCx - 170.0f, 445.0f)) - 58.0f;
    col = mix(col, float3(1.00f, 0.26f, 0.38f), 1.0f - smoothstep(-1.0f, 1.0f, dA));
    float dB = length(pt - float2(stageCx + 150.0f, 435.0f)) - 64.0f;
    col = mix(col, float3(0.10f, 0.52f, 1.00f), 1.0f - smoothstep(-1.0f, 1.0f, dB));
    float dC = sdAppleBox(pt - float2(stageCx - 12.0f, 456.0f), float2(72.0f, 44.0f), 20.0f);
    col = mix(col, float3(0.04f, 0.78f, 0.56f), 1.0f - smoothstep(-1.0f, 1.0f, dC));

    return col;
}

float3 sceneMidnight(float2 pt, float2 uv, float t, float stageCx) {
    // Deep obsidian dark mode with bioluminescent glass aurora petals & bokeh
    float3 col = mix(float3(0.022f, 0.032f, 0.075f), float3(0.055f, 0.032f, 0.115f), uv.y);

    float2 p = (pt - float2(stageCx, 410.0f)) / 260.0f;
    float ang = atan2(p.y, p.x);
    float rad = length(p);

    // Glowing iridescent aurora petals (filmic soft rolloff so white text stays crisp)
    float petal1 = exp(-pow(rad - (0.68f + 0.24f * sin(ang * 3.0f + t * 0.45f)), 2.0f) * 18.0f);
    float petal2 = exp(-pow(rad - (0.95f + 0.22f * cos(ang * 4.0f - t * 0.36f)), 2.0f) * 14.0f);
    col += float3(0.00f, 0.72f, 0.92f) * petal1 * 0.66f;
    col += float3(0.92f, 0.20f, 0.58f) * petal2 * 0.60f;
    col += float3(0.42f, 0.22f, 0.92f) * exp(-rad * rad * 1.5f) * 0.46f;

    // Luminous drifting bokeh orbs
    for (int i = 0; i < 6; ++i) {
        float fi = float(i);
        float2 bp = float2(
            stageCx + sin(t * (0.28f + fi * 0.07f) + fi * 1.7f) * 260.0f,
            390.0f + cos(t * (0.22f + fi * 0.06f) + fi * 2.3f) * 180.0f
        );
        float d = length(pt - bp);
        float core = exp(-d * d / 2600.0f);
        float3 bcol = (i % 3 == 0) ? float3(0.12f, 0.84f, 0.96f)
                    : (i % 3 == 1) ? float3(0.96f, 0.42f, 0.16f)
                                   : float3(0.82f, 0.26f, 0.96f);
        col += bcol * core * 0.46f;
    }

    // Soft photographic shoulder so Midnight never clips to flat white
    col = col / (1.0f + col * 0.35f);

    // Crisp hairline starlight rings
    float ring1 = 1.0f - smoothstep(0.6f, 1.8f, abs(length(pt - float2(stageCx, 410.0f)) - 175.0f));
    float ring2 = 1.0f - smoothstep(0.6f, 1.8f, abs(length(pt - float2(stageCx, 410.0f)) - 255.0f));
    col += float3(0.65f, 0.82f, 1.0f) * (ring1 * 0.32f + ring2 * 0.20f);

    return col;
}

float3 sceneGrid(float2 pt, float2 uv, float t, float stageCx) {
    // High-contrast precision optical calibration lab
    float3 col = mix(float3(0.065f, 0.085f, 0.130f), float3(0.095f, 0.125f, 0.185f), uv.y);

    // Subtle micro-checkerboard
    float2 cell = floor(pt / 32.0f);
    float chk = fmod(cell.x + cell.y, 2.0f);
    col += float3(0.045f, 0.055f, 0.075f) * chk;

    // Fine 32pt + bold 128pt grid lines
    float2 f32 = abs(fract(pt / 32.0f + 0.5f) - 0.5f) * 32.0f;
    float2 f128 = abs(fract(pt / 128.0f + 0.5f) - 0.5f) * 128.0f;
    float l32 = 1.0f - smoothstep(0.5f, 1.3f, min(f32.x, f32.y));
    float l128 = 1.0f - smoothstep(0.7f, 1.6f, min(f128.x, f128.y));
    col = mix(col, float3(0.32f, 0.44f, 0.62f), l32 * 0.55f);
    col = mix(col, float3(0.82f, 0.90f, 1.00f), l128 * 0.68f);

    // Concentric optical reticle around stage center
    float r = length(pt - float2(stageCx, 420.0f));
    float rings = 1.0f - smoothstep(0.6f, 1.6f, abs(fract(r / 56.0f + 0.5f) - 0.5f) * 56.0f);
    col = mix(col, float3(0.35f, 0.85f, 1.0f), rings * 0.42f * smoothstep(320.0f, 120.0f, r));

    // Vibrant horizontal optical spectrum ribbon for dispersion testing
    float specBand = 1.0f - smoothstep(26.0f, 29.0f, abs(pt.y - 446.0f));
    if (specBand > 0.001f) {
        float h = fract((pt.x - stageCx) / 520.0f + 0.5f + t * 0.04f);
        float3 rainbow = clamp(abs(fmod(h * 6.0f + float3(0.0f, 4.0f, 2.0f), 6.0f) - 3.0f) - 1.0f, 0.0f, 1.0f);
        // Fine white vertical ticks inside spectrum bar
        float ticks = 1.0f - smoothstep(0.6f, 1.5f, abs(fract(pt.x / 24.0f + 0.5f) - 0.5f) * 24.0f);
        rainbow = mix(rainbow, float3(1.0f), ticks * 0.45f);
        col = mix(col, rainbow, specBand * 0.94f);
    }

    return col;
}

float3 evalBackground(float2 pt, constant Uniforms &u,
                      device const BgGlyph *bgGlyphs, device const float *atlas) {
    float2 uv = pt / max(u.viewport.xy, float2(1.0f));
    float t = u.viewport.z;
    float stageCx = u.viewport.w;
    int sc = int(u.optics1.y + 0.5f);
    bool showTiles = int(u.optics1.w + 0.5f) != 3;

    float3 col;
    if (sc == 1) col = sceneStudio(pt, uv, t, stageCx);
    else if (sc == 2) col = sceneMidnight(pt, uv, t, stageCx);
    else if (sc == 3) col = sceneGrid(pt, uv, t, stageCx);
    else col = sceneTahoe(pt, uv, t, stageCx, showTiles);

    // Composite crisp background typography directly into the optical scene
    // so Liquid Glass bends, magnifies, and disperses real SF Pro letters!
    if (pt.y > 70.0f && pt.y < 635.0f) {
        int count = int(u.meta.y + 0.5f);
        for (int i = 0; i < count; ++i) {
            BgGlyph g = bgGlyphs[i];
            float2 rel = (pt - g.box.xy) / g.box.z;
            if (rel.x >= 0.0f && rel.x <= 1.0f && rel.y >= 0.0f && rel.y <= 1.0f) {
                float cov = sampleAtlas(atlas, rel, uint(g.box.w));
                // Contour sharpening for large display numerals ("09:41") so 44pt atlas is Retina razor-sharp!
                if (g.box.z > 82.0f) {
                    float edge = clamp(24.0f / g.box.z, 0.08f, 0.30f);
                    cov = smoothstep(0.50f - edge, 0.50f + edge, cov);
                }
                if (cov > 0.002f) {
                    col = mix(col, g.color.rgb, cov * g.color.a);
                }
            }
        }
    }
    return col;
}

// ---------------------------------------------------------------------------
// Multi-Pass GPU Background + 4-Level Dual Kawase Frosted Blur Pyramid
// ---------------------------------------------------------------------------

half4 sampleHalf4(device const half4 *img, float2 uv, uint2 size) {
    float2 p = clamp(uv * float2(size) - 0.5f, float2(0.0f), float2(size) - 1.001f);
    uint2 ij = min(uint2(p), size - 2u);
    float2 f = p - float2(ij);
    uint k = ij.y * size.x + ij.x;
    half4 a = mix(img[k], img[k + 1u], half(f.x));
    half4 b = mix(img[k + size.x], img[k + size.x + 1u], half(f.x));
    return mix(a, b, half(f.y));
}

// 13-tap Jimenez / Dual-Kawase tent downsample: buttery Gaussian frost, zero ringing.
half4 kawaseDown13(device const half4 *src, uint2 srcSize, uint2 dstSize, uint idx) {
    uint x = idx % dstSize.x;
    uint y = idx / dstSize.x;
    float2 uv = (float2(x, y) + 0.5f) / float2(dstSize);
    float2 step = 1.65f / float2(srcSize);

    half4 c = sampleHalf4(src, uv, srcSize);
    half4 d0 = sampleHalf4(src, uv + float2(-step.x, -step.y) * 0.5f, srcSize);
    half4 d1 = sampleHalf4(src, uv + float2( step.x, -step.y) * 0.5f, srcSize);
    half4 d2 = sampleHalf4(src, uv + float2(-step.x,  step.y) * 0.5f, srcSize);
    half4 d3 = sampleHalf4(src, uv + float2( step.x,  step.y) * 0.5f, srcSize);

    half4 o0 = sampleHalf4(src, uv + float2(-step.x,  0.0f), srcSize);
    half4 o1 = sampleHalf4(src, uv + float2( step.x,  0.0f), srcSize);
    half4 o2 = sampleHalf4(src, uv + float2( 0.0f, -step.y), srcSize);
    half4 o3 = sampleHalf4(src, uv + float2( 0.0f,  step.y), srcSize);

    half4 k0 = sampleHalf4(src, uv + float2(-step.x, -step.y), srcSize);
    half4 k1 = sampleHalf4(src, uv + float2( step.x, -step.y), srcSize);
    half4 k2 = sampleHalf4(src, uv + float2(-step.x,  step.y), srcSize);
    half4 k3 = sampleHalf4(src, uv + float2( step.x,  step.y), srcSize);

    return c * half(0.125f)
         + (d0 + d1 + d2 + d3) * half(0.125f)
         + (o0 + o1 + o2 + o3) * half(0.0625f)
         + (k0 + k1 + k2 + k3) * half(0.03125f);
}

kernel void render_bg(constant Uniforms &u [[buffer(0)]],
                      device const float *atlas [[buffer(3)]],
                      device const BgGlyph *bgGlyphs [[buffer(4)]],
                      device half4 *bg0 [[buffer(5)]],
                      uint idx [[thread_position_in_grid]]) {
    uint x = idx % BG_W;
    uint y = idx / BG_W;
    float2 uv = (float2(x, y) + 0.5f) / float2(BG_W, BG_H);
    float2 pt = uv * u.viewport.xy;
    float3 col = evalBackground(pt, u, bgGlyphs, atlas);
    bg0[idx] = half4(half3(col), half(1.0f));
}

kernel void blur_down1(device const half4 *bg0 [[buffer(5)]],
                       device half4 *blur1 [[buffer(6)]],
                       uint idx [[thread_position_in_grid]]) {
    blur1[idx] = kawaseDown13(bg0, uint2(BG_W, BG_H), uint2(L1_W, L1_H), idx);
}

kernel void blur_down2(device const half4 *blur1 [[buffer(6)]],
                       device half4 *blur2 [[buffer(7)]],
                       uint idx [[thread_position_in_grid]]) {
    blur2[idx] = kawaseDown13(blur1, uint2(L1_W, L1_H), uint2(L2_W, L2_H), idx);
}

kernel void blur_down3(device const half4 *blur2 [[buffer(7)]],
                       device half4 *blur3 [[buffer(8)]],
                       uint idx [[thread_position_in_grid]]) {
    blur3[idx] = kawaseDown13(blur2, uint2(L2_W, L2_H), uint2(L3_W, L3_H), idx);
}

kernel void blur_down4(device const half4 *blur3 [[buffer(8)]],
                       device half4 *blur4 [[buffer(9)]],
                       uint idx [[thread_position_in_grid]]) {
    blur4[idx] = kawaseDown13(blur3, uint2(L3_W, L3_H), uint2(L4_W, L4_H), idx);
}

// ---------------------------------------------------------------------------
// Continuous Optical Backdrop Sampler (Full-Retina L0 -> L1 -> L2 -> L3 -> L4)
// ---------------------------------------------------------------------------

float3 sampleBlurredMip(float2 uv, float level,
                        device const half4 *blur1,
                        device const half4 *blur2,
                        device const half4 *blur3,
                        device const half4 *blur4) {
    float2 uvc = clamp(uv, float2(0.001f), float2(0.999f));
    if (level <= 1.0f) {
        return float3(sampleHalf4(blur1, uvc, uint2(L1_W, L1_H)).rgb);
    } else if (level <= 2.0f) {
        float3 a = float3(sampleHalf4(blur1, uvc, uint2(L1_W, L1_H)).rgb);
        float3 b = float3(sampleHalf4(blur2, uvc, uint2(L2_W, L2_H)).rgb);
        return mix(a, b, level - 1.0f);
    } else if (level <= 3.0f) {
        float3 a = float3(sampleHalf4(blur2, uvc, uint2(L2_W, L2_H)).rgb);
        float3 b = float3(sampleHalf4(blur3, uvc, uint2(L3_W, L3_H)).rgb);
        return mix(a, b, level - 2.0f);
    } else {
        float3 a = float3(sampleHalf4(blur3, uvc, uint2(L3_W, L3_H)).rgb);
        float3 b = float3(sampleHalf4(blur4, uvc, uint2(L4_W, L4_H)).rgb);
        return mix(a, b, clamp(level - 3.0f, 0.0f, 1.0f));
    }
}

float3 sampleBackdrop(float2 pt, float blurAmt, constant Uniforms &u,
                      device const BgGlyph *bgGlyphs, device const float *atlas,
                      device const half4 *blur1, device const half4 *blur2,
                      device const half4 *blur3, device const half4 *blur4) {
    float2 uv = clamp(pt / max(u.viewport.xy, float2(1.0f)), float2(0.001f), float2(0.999f));
    float mip = clamp(blurAmt, 0.0f, 1.0f) * 3.6f;
    if (mip < 0.02f) {
        return evalBackground(pt, u, bgGlyphs, atlas);
    }
    if (mip < 1.0f) {
        float3 sharp = evalBackground(pt, u, bgGlyphs, atlas);
        float3 soft1 = float3(sampleHalf4(blur1, uv, uint2(L1_W, L1_H)).rgb);
        return mix(sharp, soft1, mip);
    }
    // Subtle 4-tap rotated smooth lookup prevents any bilinear grid artifact on deep frost.
    float2 rad = float2(0.0018f, 0.0028f) * (mip - 0.6f);
    float3 c = sampleBlurredMip(uv, mip, blur1, blur2, blur3, blur4) * 0.40f;
    c += sampleBlurredMip(uv + float2( rad.x,  rad.y), mip, blur1, blur2, blur3, blur4) * 0.15f;
    c += sampleBlurredMip(uv + float2(-rad.x,  rad.y), mip, blur1, blur2, blur3, blur4) * 0.15f;
    c += sampleBlurredMip(uv + float2( rad.x, -rad.y), mip, blur1, blur2, blur3, blur4) * 0.15f;
    c += sampleBlurredMip(uv + float2(-rad.x, -rad.y), mip, blur1, blur2, blur3, blur4) * 0.15f;
    return c;
}

// ---------------------------------------------------------------------------
// Layer A Unified Liquid Glass Field (Liquid Droplets + Floating UI Bars/Cards)
// ---------------------------------------------------------------------------

struct FieldHit {
    float sd;
    float bevelW;
    float dome;
    float press;
    float isDroplet;
    float isPanel;
    float minHalf;
};

FieldHit evalLayerA(float2 pt, constant Uniforms &u, device const Shape *shapes) {
    int count = int(u.meta.x + 0.5f);
    float mergeK = u.optics1.x;

    // 1. Evaluate freely draggable liquid droplets with strong cubic smin fusion
    float dLiq = 1e5f;
    float bevelLiq = 34.0f;
    float domeLiq = 0.55f;
    float pressLiq = 0.0f;
    float minHLiq = 52.0f;
    bool hasLiq = false;

    // 2. Evaluate base Apple UI glass bars & cards
    float dUi = 1e5f;
    float bevelUi = 24.0f;
    float domeUi = 0.08f;
    float pressUi = 0.0f;
    float isPanelUi = 0.0f;
    float minHUi = 24.0f;

    for (int i = 0; i < count; ++i) {
        Shape s = shapes[i];
        float group = s.geom.w;
        if (group > 2.5f) continue; // Layer B elevated controls handled separately

        float2 hw = s.rect.zw;
        float sd = sdAppleBox(pt - s.rect.xy, hw, s.geom.x);
        float minH = min(hw.x, hw.y);
        float bev = clamp((16.0f + 26.0f * u.optics0.w) * s.geom.y, 10.0f, minH);

        if (group < 1.5f) {
            if (!hasLiq) {
                dLiq = sd;
                bevelLiq = bev;
                domeLiq = s.geom.z;
                pressLiq = s.style.w;
                minHLiq = minH;
                hasLiq = true;
            } else {
                float2 sm = sminCubic(dLiq, sd, mergeK);
                dLiq = sm.x;
                float w = sm.y;
                bevelLiq = mix(bevelLiq, bev, w);
                domeLiq = mix(domeLiq, s.geom.z, w);
                pressLiq = max(pressLiq, s.style.w * w);
                minHLiq = mix(minHLiq, minH, w);
            }
        } else {
            if (sd < dUi) {
                dUi = sd;
                bevelUi = bev;
                domeUi = s.geom.z;
                pressUi = s.style.w;
                isPanelUi = (s.style.x > 0.5f && s.style.x < 1.5f) ? 1.0f : 0.0f;
                minHUi = minH;
            }
        }
    }

    FieldHit out;
    if (!hasLiq) {
        out.sd = dUi;
        out.bevelW = bevelUi;
        out.dome = domeUi;
        out.press = pressUi;
        out.isDroplet = 0.0f;
        out.isPanel = isPanelUi;
        out.minHalf = minHUi;
        return out;
    }

    // Soft surface-tension bridge when dragging a liquid droplet right up against a UI pill!
    float bridgeK = mergeK * 0.42f;
    float2 m = sminCubic(dLiq, dUi, bridgeK);
    float wUi = m.y;
    out.sd = m.x;
    out.bevelW = mix(bevelLiq, bevelUi, wUi);
    out.dome = mix(domeLiq, domeUi, wUi);
    out.press = mix(pressLiq, pressUi, wUi);
    out.isDroplet = 1.0f - wUi;
    out.isPanel = isPanelUi * wUi;
    out.minHalf = mix(minHLiq, minHUi, wUi);
    return out;
}

float evalLayerADistOnly(float2 pt, constant Uniforms &u, device const Shape *shapes) {
    int count = int(u.meta.x + 0.5f);
    float mergeK = u.optics1.x;
    float dLiq = 1e5f;
    float dUi = 1e5f;
    bool hasLiq = false;
    for (int i = 0; i < count; ++i) {
        Shape s = shapes[i];
        float group = s.geom.w;
        if (group > 2.5f) continue;
        float sd = sdAppleBox(pt - s.rect.xy, s.rect.zw, s.geom.x);
        if (group < 1.5f) {
            dLiq = hasLiq ? sminCubic(dLiq, sd, mergeK).x : sd;
            hasLiq = true;
        } else {
            dUi = min(dUi, sd);
        }
    }
    if (!hasLiq) return dUi;
    return sminCubic(dLiq, dUi, mergeK * 0.42f).x;
}

// ---------------------------------------------------------------------------
// Apple Vibrancy & Material Tone Curve
// ---------------------------------------------------------------------------

float3 adjustVibrancy(float3 c, float sat) {
    float luma = dot(c, float3(0.2126f, 0.7152f, 0.0722f));
    return clamp(mix(float3(luma), c, sat), 0.0f, 1.35f);
}

// Core physically based Liquid Glass shading used for BOTH Layer A and Layer B.
float3 shadeGlassOptical(float2 pt, float sd, float2 n2d, float bevelW, float dome,
                         float press, float isDroplet, float isPanel, float minHalf,
                         float3 sharpBg, constant Uniforms &u,
                         device const BgGlyph *bgGlyphs, device const float *atlas,
                         device const half4 *blur1, device const half4 *blur2,
                         device const half4 *blur3, device const half4 *blur4) {
    float depth = max(0.0f, -sd);
    float mat = u.optics1.z;
    float ior = u.optics0.x;
    float baseBlur = u.optics0.y;
    float dispAmt = u.optics0.z;
    float bevelCtrl = u.optics0.w;

    // 1. Apple Convex Squircle Heightfield: h(x) = (1 - (1 - x)^4)^(1/4)
    float x = clamp(depth / max(bevelW, 4.0f), 0.0f, 1.0f);
    float omx = 1.0f - x;
    float omx4 = omx * omx * omx * omx;
    float baseH = max(1e-4f, 1.0f - omx4);
    float h = pow(baseH, 0.25f);
    float dhdx = min((omx * omx * omx) / pow(baseH, 0.75f), 2.85f);

    // Subtle convex dome curvature inside loupes/droplets/bubbles for real lens magnification!
    float radialFrac = clamp(1.0f - depth / max(minHalf, 16.0f), 0.0f, 1.0f);
    float domeSlope = dome * radialFrac * 0.42f;
    float slopeMag = dhdx * (0.52f + 0.58f * bevelCtrl) + domeSlope;

    // Touch / click expanding optical surface ripple
    float2 rVec = pt - u.meta.zw;
    float rDist = length(rVec);
    float rAge = u.viewport.z - u.anim.x;
    float2 rippleN = float2(0.0f);
    float rippleGlow = 0.0f;
    if (rAge >= 0.0f && rAge < 1.3f) {
        float wave = rDist * 0.11f - rAge * 18.0f;
        float env = exp(-rAge * 3.1f - rDist * 0.0085f) * smoothstep(0.0f, 14.0f, rDist);
        rippleN = normalize(rVec + float2(1e-5f)) * (cos(wave) * env * 0.22f);
        rippleGlow = max(0.0f, sin(wave)) * env * 0.20f;
    }

    float3 N = normalize(float3(n2d * slopeMag + rippleN, 1.0f));
    float fresnel = pow(1.0f - N.z, 2.8f);

    // 2. Physical Snell's Law Refraction + 5-Band Spectral Chromatic Dispersion
    float thickness = (18.0f + 34.0f * bevelCtrl) * (0.45f + 0.55f * h) * (1.0f + press * 0.18f);
    if (isDroplet > 0.5f) thickness *= 1.28f;
    if (isPanel > 0.5f) thickness *= 0.82f;

    // Effective blur: droplets stay cleaner/more crystal than frosted panels,
    // and curved bevel rims preserve sharper caustics than flat panel interiors.
    float effBlur = baseBlur;
    if (isDroplet > 0.5f) effBlur *= 0.42f;
    else if (isPanel > 0.5f) effBlur = clamp(baseBlur * 1.18f + 0.10f, 0.0f, 1.0f);
    effBlur *= mix(0.55f, 1.0f, smoothstep(0.0f, 0.65f, x));

    float3 refracted;
    float dispEdge = dispAmt * (1.0f - N.z) * (isDroplet > 0.5f ? 1.35f : 1.0f);
    if (dispEdge > 0.005f) {
        // 5-wavelength spectral integration (Red, Amber, Green, Cyan, Violet) -> silky Apple prism!
        const float offsets[5] = { -1.0f, -0.5f, 0.0f, 0.5f, 1.0f };
        const float3 weights[5] = {
            float3(0.42f, 0.00f, 0.00f),
            float3(0.46f, 0.34f, 0.00f),
            float3(0.12f, 0.44f, 0.12f),
            float3(0.00f, 0.22f, 0.46f),
            float3(0.00f, 0.00f, 0.42f)
        };
        float dispSpread = 0.125f * dispAmt;
        refracted = float3(0.0f);
        for (int s = 0; s < 5; ++s) {
            float iorS = max(1.02f, ior + offsets[s] * dispSpread);
            float3 T = refract(float3(0.0f, 0.0f, -1.0f), N, 1.0f / iorS);
            float2 dpt = (T.xy / max(0.28f, abs(T.z))) * thickness;
            float3 samp = sampleBackdrop(pt + dpt, effBlur, u, bgGlyphs, atlas, blur1, blur2, blur3, blur4);
            refracted += samp * weights[s];
        }
    } else {
        float3 T = refract(float3(0.0f, 0.0f, -1.0f), N, 1.0f / ior);
        float2 dpt = (T.xy / max(0.28f, abs(T.z))) * thickness;
        refracted = sampleBackdrop(pt + dpt, effBlur, u, bgGlyphs, atlas, blur1, blur2, blur3, blur4);
    }

    // 3. Adaptive Local Luminance Sensing & Apple Vibrancy Boost
    float2 uvNorm = clamp(pt / max(u.viewport.xy, float2(1.0f)), float2(0.001f), float2(0.999f));
    float3 ambientBg = float3(sampleHalf4(blur4, uvNorm, uint2(L4_W, L4_H)).rgb);
    float bgLuma = dot(ambientBg, float3(0.2126f, 0.7152f, 0.0722f));
    bool darkInk = u.sliders1.z > 0.5f;

    float satBoost = (mat > 2.5f) ? 1.32f : (mat > 1.5f ? 1.14f : 1.24f);
    float3 glass = adjustVibrancy(refracted, satBoost);

    // Subtle Apple tonal compression & adaptive material veil
    if (mat < 0.5f) {
        // CLEAR: crystal-clear optical glass with delicate luminous lift
        float3 veil = darkInk ? float3(1.00f) : float3(0.10f, 0.14f, 0.24f);
        float veilA = darkInk ? 0.08f : (isPanel > 0.5f ? 0.14f : 0.05f);
        glass = mix(glass, veil, veilA);
    } else if (mat < 1.5f) {
        // REGULAR: balanced iOS 26 / macOS Tahoe adaptive Liquid Glass
        if (darkInk) {
            // Light-mode adaptive glass (Studio): crisp luminous alabaster frost
            float3 lightVeil = float3(0.97f, 0.985f, 1.00f);
            float veilA = isDroplet > 0.5f ? 0.12f : (isPanel > 0.5f ? 0.34f : 0.26f);
            glass = mix(glass, lightVeil, veilA);
        } else {
            // Vibrancy-balanced translucent glass over colorful wallpapers (keeps white ink razor-legible!)
            float3 coolMist = mix(float3(0.10f, 0.14f, 0.24f), float3(0.18f, 0.24f, 0.36f), 1.0f - bgLuma);
            float veilA = isDroplet > 0.5f ? 0.06f : (isPanel > 0.5f ? 0.24f : 0.18f);
            glass = mix(glass, coolMist, veilA);
            // Delicate pearl lift inside droplets so they glisten over dark water too
            if (isDroplet > 0.5f) {
                glass = mix(glass, float3(0.95f, 0.98f, 1.00f), 0.06f);
            }
        }
    } else if (mat < 2.5f) {
        // DARK: Tahoe obsidian smoky glass with luminous edges
        float3 darkTint = float3(0.045f, 0.062f, 0.098f);
        float veilA = isDroplet > 0.5f ? 0.22f : (isPanel > 0.5f ? 0.46f : 0.36f);
        glass = mix(glass, darkTint, veilA);
    } else {
        // TINTED: rich translucent sapphire-cyan adaptive jewel glass
        float3 jewel = mix(float3(0.06f, 0.38f, 0.88f), float3(0.12f, 0.52f, 0.96f), bgLuma);
        float veilA = isDroplet > 0.5f ? 0.18f : (isPanel > 0.5f ? 0.34f : 0.26f);
        glass = mix(glass, jewel, veilA);
    }

    // 4. Dual Opposing Fresnel Specular Rim + Inner Bevel Depth (THE Apple Liquid Glass signature!)
    float2 lightDir = normalize(float2(-0.66f, -0.75f) + (u.mouse.zw - 0.5f) * 0.48f);
    float rimThin = exp(-depth * 0.82f);          // crisp 1.2pt razor inner specular lip
    float rimMid  = exp(-depth * 0.24f) * (1.0f - N.z); // curved bevel sheen
    float rimSoft = exp(-depth * 0.07f) * fresnel;      // broad interior Fresnel scatter

    float alignTop = pow(max(0.0f, dot(-n2d, lightDir)), 1.55f);
    float alignBot = pow(max(0.0f, dot( n2d, lightDir)), 2.10f);
    float graze = pow(1.0f - abs(dot(n2d, lightDir)), 2.0f);

    // Subtle dark internal reflection trough right behind the brightest lip (creates real thickness!)
    float innerTrough = exp(-pow((depth - 3.6f) * 0.34f, 2.0f)) * (0.06f + 0.10f * (1.0f - bgLuma));
    glass *= (1.0f - innerTrough * (isDroplet > 0.5f ? 1.15f : 0.75f));

    // Iridescent prismatic tint along the sharpest grazing specular rim
    float3 rimTint = float3(1.0f);
    if (dispAmt > 0.05f) {
        float phase = dot(n2d, float2(0.8f, -0.6f)) * 2.2f;
        float3 prism = 0.5f + 0.5f * cos(phase + float3(0.0f, 2.094f, 4.188f));
        rimTint = mix(float3(1.0f), mix(float3(1.0f), prism, 0.34f), dispAmt * 0.75f);
    }

    float rimGain = mix(1.08f, 0.86f, smoothstep(0.35f, 0.85f, bgLuma));
    if (mat > 1.5f && mat < 2.5f) rimGain *= 1.12f; // crisp bright rim on Dark glass

    float specThin = rimThin * (0.16f + 0.96f * alignTop + 0.52f * alignBot + 0.10f * graze);
    float specMid  = rimMid  * (0.10f + 0.38f * alignTop + 0.18f * alignBot);
    float specSoft = rimSoft * (0.18f + 0.30f * alignTop);

    // Overhead subtle glass dome sheen gradient
    float topSheen = max(0.0f, dot(-N.xy, lightDir)) * 0.11f * (0.5f + 0.5f * isDroplet);

    glass += rimTint * (specThin * 0.76f + specMid * 0.55f + specSoft * 0.48f) * rimGain;
    glass += float3(1.0f, 0.99f, 1.0f) * (topSheen + rippleGlow + press * 0.06f);

    // Subtle crisp 0.75pt dark edge hairline on ultra-bright Studio backgrounds so Clear glass reads effortlessly
    if (bgLuma > 0.68f) {
        float hairline = exp(-depth * 1.4f) * (bgLuma - 0.68f) * 0.52f;
        glass *= (1.0f - hairline * (1.0f - alignTop));
    }

    return glass;
}

// ---------------------------------------------------------------------------
// In-Glass UI Surfaces (Tab Bar Icons, Toggle Tracks, Slider Tracks, Media Art)
// Evaluated BEFORE Layer B so the Tab Bar Bubble & Slider Thumbs refract them!
// ---------------------------------------------------------------------------

float3 drawTabBarContent(float2 pt, float3 baseCol, constant Uniforms &u) {
    float4 tr = u.tab_rect;
    if (pt.x < tr.x - 10.0f || pt.x > tr.x + tr.z + 10.0f ||
        pt.y < tr.y - 10.0f || pt.y > tr.y + tr.w + 10.0f) return baseCol;

    bool darkInk = u.sliders1.z > 0.5f;
    float3 ink = darkInk ? float3(0.08f, 0.10f, 0.16f) : float3(0.98f, 0.99f, 1.00f);
    float3 accent = float3(0.14f, 0.62f, 1.00f);
    if (!darkInk) accent = float3(0.45f, 0.84f, 1.00f);

    int activeTab = int(u.optics1.w + 0.5f);
    const int icons[4] = { 3, 4, 5, 6 };
    for (int i = 0; i < 4; ++i) {
        float cx = tr.x + 8.0f + (float(i) + 0.5f) * 90.0f;
        float cy = tr.y + 25.0f;
        float2 p = (pt - float2(cx, cy)) / 12.5f;
        if (abs(p.x) < 1.25f && abs(p.y) < 1.25f) {
            float d = iconSDF(p, icons[i]);
            float a = 1.0f - smoothstep(-0.08f, 0.08f, d);
            if (a > 0.001f) {
                float active = 1.0f - clamp(abs(u.anim.z - float(i)), 0.0f, 1.0f);
                float3 ic = mix(ink * 0.82f, mix(ink, accent, 0.55f), max(active, (i == activeTab ? 0.6f : 0.0f)));
                baseCol = mix(baseCol, ic, a * mix(0.76f, 1.0f, active));
            }
        }
    }
    return baseCol;
}

float3 drawControlCenterContent(float2 pt, float3 baseCol, constant Uniforms &u) {
    if (u.anim.y < 0.02f) return baseCol;
    float4 pr = u.panel_rect;
    if (pt.x < pr.x - 4.0f || pt.x > pr.x + pr.z + 4.0f ||
        pt.y < pr.y - 4.0f || pt.y > pr.y + pr.w + 4.0f) return baseCol;

    bool darkInk = u.sliders1.z > 0.5f;
    float3 divCol = darkInk ? float3(0.15f, 0.20f, 0.30f) : float3(1.0f);
    float3 trackBg = darkInk ? float3(0.16f, 0.20f, 0.28f) : float3(1.0f);
    float trackBgA = darkInk ? 0.18f : 0.22f;
    float3 fillCol = darkInk ? float3(0.05f, 0.48f, 1.00f) : float3(0.95f, 0.98f, 1.00f);
    if (u.optics1.z > 2.5f) fillCol = float3(0.55f, 0.92f, 1.00f);

    // Subtle hairline dividers
    float dDiv1 = abs(pt.y - (pr.y + 58.0f));
    float dDiv2 = abs(pt.y - (pr.y + 222.0f));
    if (pt.x >= pr.x + 22.0f && pt.x <= pr.x + pr.z - 22.0f) {
        float divM = max(1.0f - smoothstep(0.35f, 1.0f, dDiv1),
                         1.0f - smoothstep(0.35f, 1.0f, dDiv2));
        baseCol = mix(baseCol, divCol, divM * 0.16f);
    }

    // 3 iOS 26 Toggle Switch tracks
    float tVals[3] = { u.toggles.x, u.toggles.y, u.toggles.z };
    for (int r = 0; r < 3; ++r) {
        float2 c = float2(pr.x + 226.0f + 28.0f, pr.y + 78.0f + float(r) * 48.0f + 15.0f);
        float d = sdRoundBox(pt - c, float2(28.0f, 15.0f), 15.0f);
        if (d < 1.5f) {
            float m = 1.0f - smoothstep(-0.75f, 0.75f, d);
            float on = clamp(tVals[r], 0.0f, 1.0f);
            float3 offCol = darkInk ? float3(0.62f, 0.66f, 0.74f) : float3(0.32f, 0.36f, 0.44f);
            float3 onCol = float3(0.20f, 0.78f, 0.35f); // Authentic iOS #34C759 green
            float3 tc = mix(offCol, onCol, on);
            // Subtle inner recessed shadow inside switch track
            float inner = smoothstep(0.0f, 4.5f, -d);
            tc *= mix(0.86f, 1.04f, inner);
            baseCol = mix(baseCol, tc, m * mix(0.56f, 0.92f, on));
        }
    }

    // 5 iOS 26 Slider tracks + colored fills
    float sVals[5] = { u.sliders0.x, u.sliders0.y, u.sliders0.z, u.sliders0.w, u.sliders1.x };
    for (int s = 0; s < 5; ++s) {
        float tx = pr.x + 24.0f;
        float ty = pr.y + 266.0f + float(s) * 62.0f + 4.0f;
        float tw = 258.0f;
        float d = sdRoundBox(pt - float2(tx + tw * 0.5f, ty), float2(tw * 0.5f, 3.8f), 3.8f);
        if (d < 1.5f) {
            float m = 1.0f - smoothstep(-0.75f, 0.75f, d);
            float fillEnd = tx + clamp(sVals[s], 0.0f, 1.0f) * tw;
            float inFill = 1.0f - smoothstep(-1.0f, 1.0f, pt.x - fillEnd);
            float3 trCol = mix(baseCol, trackBg, trackBgA);
            trCol = mix(trCol, fillCol, inFill * 0.92f);
            baseCol = mix(baseCol, trCol, m);
        }
    }

    return baseCol;
}

float3 drawMediaContent(float2 pt, float3 baseCol, constant Uniforms &u) {
    if (int(u.optics1.w + 0.5f) != 3) return baseCol;
    float4 mc = u.media_rect;
    if (pt.x < mc.x - 4.0f || pt.x > mc.x + mc.z + 4.0f ||
        pt.y < mc.y - 4.0f || pt.y > mc.y + mc.w + 4.0f) return baseCol;

    bool darkInk = u.sliders1.z > 0.5f;
    float3 trackBg = darkInk ? float3(0.16f, 0.20f, 0.28f) : float3(1.0f);
    float3 fillCol = darkInk ? float3(0.05f, 0.48f, 1.00f) : float3(0.97f, 0.99f, 1.00f);

    // 1. Vibrant iridescent procedural album artwork squircle (72x72)
    float2 artC = float2(mc.x + 60.0f, mc.y + 62.0f);
    float dArt = sdAppleBox(pt - artC, float2(36.0f, 36.0f), 14.0f);
    if (dArt < 1.5f) {
        float2 lp = (pt - artC) / 36.0f;
        float t = u.viewport.z;
        float3 art = mix(float3(0.12f, 0.28f, 0.98f), float3(1.00f, 0.34f, 0.62f),
                         0.5f + 0.5f * sin(lp.x * 2.4f + lp.y * 1.8f + t * 0.7f));
        float orb = exp(-length(lp - float2(0.22f * cos(t * 0.6f), -0.18f)) * 2.6f);
        art += float3(0.35f, 0.95f, 1.00f) * orb * 0.75f;
        float ring = 1.0f - smoothstep(0.05f, 0.12f, abs(length(lp) - 0.52f));
        art = mix(art, float3(1.0f), ring * 0.42f);
        baseCol = mix(baseCol, art, 1.0f - smoothstep(-0.8f, 0.8f, dArt));
    }

    // 2. Live animated 16-bar translucent audio spectrum
    for (int i = 0; i < 16; ++i) {
        float bx = mc.x + 112.0f + float(i) * 17.5f;
        float phase = u.viewport.z * (4.2f + float(i % 5) * 0.7f) + float(i) * 0.85f;
        float amp = mix(0.18f, 0.32f + 0.68f * (0.5f + 0.5f * sin(phase)), u.anim.w);
        float bh = 3.0f + amp * 13.0f;
        float dBar = sdRoundBox(pt - float2(bx, mc.y + 98.0f), float2(3.2f, bh), 3.0f);
        if (dBar < 1.5f) {
            float m = 1.0f - smoothstep(-0.7f, 0.7f, dBar);
            float3 bc = mix(float3(0.35f, 0.85f, 1.0f), float3(1.0f, 0.55f, 0.85f), float(i) / 15.0f);
            baseCol = mix(baseCol, bc, m * 0.78f);
        }
    }

    // 3. Play/Pause circular glass halo well
    float dWell = length(pt - float2(mc.x + mc.z * 0.5f, mc.y + 180.0f)) - 25.0f;
    if (dWell < 1.5f) {
        float m = 1.0f - smoothstep(-0.8f, 0.8f, dWell);
        float rim = exp(-max(0.0f, -dWell) * 0.9f);
        baseCol = mix(baseCol, baseCol * 1.15f + float3(0.16f) + float3(0.28f) * rim, m * 0.45f);
    }

    // 4. Scrubber track & fill
    float sx = mc.x + 24.0f;
    float sw = mc.z - 48.0f;
    float dSc = sdRoundBox(pt - float2(sx + sw * 0.5f, mc.y + 140.0f), float2(sw * 0.5f, 3.8f), 3.8f);
    if (dSc < 1.5f) {
        float m = 1.0f - smoothstep(-0.75f, 0.75f, dSc);
        float inFill = 1.0f - smoothstep(-1.0f, 1.0f, pt.x - (sx + u.toggles.w * sw));
        float3 tc = mix(mix(baseCol, trackBg, 0.22f), fillCol, inFill * 0.92f);
        baseCol = mix(baseCol, tc, m);
    }

    // 5. Volume track & fill
    float vx = mc.x + 58.0f;
    float vw = mc.z - 92.0f;
    float dVl = sdRoundBox(pt - float2(vx + vw * 0.5f, mc.y + 226.0f), float2(vw * 0.5f, 3.8f), 3.8f);
    if (dVl < 1.5f) {
        float m = 1.0f - smoothstep(-0.75f, 0.75f, dVl);
        float inFill = 1.0f - smoothstep(-1.0f, 1.0f, pt.x - (vx + u.sliders1.y * vw));
        float3 tc = mix(mix(baseCol, trackBg, 0.22f), fillCol, inFill * 0.92f);
        baseCol = mix(baseCol, tc, m);
    }

    return baseCol;
}

float3 drawInGlassUI(float2 pt, float3 baseCol, constant Uniforms &u) {
    baseCol = drawTabBarContent(pt, baseCol, u);
    baseCol = drawControlCenterContent(pt, baseCol, u);
    baseCol = drawMediaContent(pt, baseCol, u);
    return baseCol;
}

// ---------------------------------------------------------------------------
// Layer B: Elevated Refractive Micro-Glass (Tab Bubble, Sliders, Toggles, Switchers)
// ---------------------------------------------------------------------------

float3 applyLayerB(float2 pt, float3 glassBase, float3 col, constant Uniforms &u, device const Shape *shapes) {
    int count = int(u.meta.x + 0.5f);
    float2 lightDir = normalize(float2(-0.66f, -0.75f) + (u.mouse.zw - 0.5f) * 0.48f);
    bool darkInk = u.sliders1.z > 0.5f;

    for (int i = 0; i < count; ++i) {
        Shape s = shapes[i];
        if (s.geom.w < 2.5f) continue;

        float2 rel = pt - s.rect.xy;
        float2 hw = s.rect.zw;
        // Quick bounding rejection
        if (abs(rel.x) > hw.x + 28.0f || abs(rel.y) > hw.y + 28.0f) continue;

        float sd = sdAppleBox(rel, hw, s.geom.x);
        int kind = int(s.style.x + 0.5f);

        // Soft elevated drop shadow directly beneath Layer B glass pill/thumb
        if (sd > -1.0f && sd < 24.0f) {
            float shDist = sdAppleBox(rel - float2(0.0f, 3.0f), hw, s.geom.x);
            float sh = exp(-max(0.0f, shDist) * 0.16f) * (1.0f - smoothstep(-1.0f, 0.5f, -sd));
            float shStr = (kind == 4) ? 0.08f : (kind == 3 ? 0.16f : 0.22f);
            col *= (1.0f - sh * shStr);
        }

        if (sd > 1.2f) continue;

        float mask = 1.0f - smoothstep(-0.75f, 0.75f, sd);
        float depth = max(0.0f, -sd);
        const float eps = 0.65f;
        float2 n2d = normalize(float2(
            sdAppleBox(rel + float2(eps, 0.0f), hw, s.geom.x) - sdAppleBox(rel - float2(eps, 0.0f), hw, s.geom.x),
            sdAppleBox(rel + float2(0.0f, eps), hw, s.geom.x) - sdAppleBox(rel - float2(0.0f, eps), hw, s.geom.x)
        ) + float2(1e-6f));

        float minH = min(hw.x, hw.y);
        float x = clamp(depth / max(minH * 0.85f, 4.0f), 0.0f, 1.0f);
        float omx = 1.0f - x;
        float h = pow(max(1e-4f, 1.0f - omx * omx * omx * omx), 0.25f);
        float slope = min((omx * omx * omx) / pow(max(1e-4f, 1.0f - omx * omx * omx * omx), 0.75f), 2.5f);
        float3 N = normalize(float3(n2d * (slope * 0.85f + s.geom.z * (1.0f - x) * 0.45f), 1.0f));

        float rimThin = exp(-depth * 0.95f);
        float alignTop = pow(max(0.0f, dot(-n2d, lightDir)), 1.6f);
        float alignBot = pow(max(0.0f, dot( n2d, lightDir)), 2.2f);
        float spec = rimThin * (0.18f + 0.92f * alignTop + 0.48f * alignBot) + (1.0f - N.z) * 0.24f;

        if (kind == 4) {
            // Top Switcher Selection Pill: silky translucent inner capsule
            float3 pillTint = darkInk ? float3(1.0f) : float3(0.95f, 0.98f, 1.0f);
            float3 elevated = mix(col * 1.06f, pillTint, darkInk ? 0.56f : 0.22f);
            elevated += float3(1.0f) * spec * 0.48f;
            col = mix(col, elevated, mask);
        } else if (kind == 3) {
            // BOTTOM TAB BAR MAGNIFYING LIQUID GLASS BUBBLE!
            // Physically refracts & magnifies the Tab Bar vector icons right underneath it!
            float lift = s.style.y;
            float3 T = refract(float3(0.0f, 0.0f, -1.0f), N, 1.0f / max(1.15f, u.optics0.x));
            float2 refractShift = (T.xy / max(0.32f, abs(T.z))) * (10.0f + 12.0f * lift) * (0.5f + 0.5f * h);

            // Subtle chromatic split on the gliding magnifying bubble!
            // Sample against clean Layer A glassBase so refracted icons have zero un-refracted ghost!
            float disp = u.optics0.z * (0.14f + 0.22f * lift);
            float3 bgR = drawTabBarContent(pt + refractShift * (1.0f - disp), glassBase, u);
            float3 bgG = drawTabBarContent(pt + refractShift, glassBase, u);
            float3 bgB = drawTabBarContent(pt + refractShift * (1.0f + disp), glassBase, u);
            float3 refCol = float3(bgR.r, bgG.g, bgB.b);

            float3 veil = darkInk ? float3(1.0f) : float3(0.94f, 0.97f, 1.0f);
            refCol = mix(refCol * (1.06f + 0.06f * lift), veil, darkInk ? 0.34f : 0.14f);
            refCol += float3(1.0f) * spec * (0.64f + 0.26f * lift);
            col = mix(col, refCol, mask);
        } else if (kind == 5) {
            // iOS 26 LIQUID GLASS SLIDER THUMB:
            // Resting: pearlescent white Apple knob; Pressed/Dragged: clear refractive glass droplet!
            float press = clamp(s.style.w, 0.0f, 1.0f);
            float3 T = refract(float3(0.0f, 0.0f, -1.0f), N, 1.0f / max(1.25f, u.optics0.x));
            float2 shift = (T.xy / max(0.35f, abs(T.z))) * (8.0f + 10.0f * press);
            float3 refractedTrack = drawInGlassUI(pt + shift, glassBase, u);

            float3 pearl = float3(0.98f, 0.99f, 1.00f) * (0.94f + 0.08f * alignTop);
            float3 crystal = refractedTrack * 1.12f + float3(1.0f) * spec * 0.82f;
            float3 thumbCol = mix(pearl + float3(0.10f) * spec, crystal, smoothstep(0.05f, 0.85f, press));
            col = mix(col, thumbCol, mask);
        } else if (kind == 6) {
            // iOS 26 LIQUID GLASS TOGGLE THUMB:
            // Morphs into crystal refractive glass while sliding!
            float motion = clamp(s.style.z, 0.0f, 1.0f);
            float3 T = refract(float3(0.0f, 0.0f, -1.0f), N, 1.0f / 1.52f);
            float2 shift = (T.xy / max(0.35f, abs(T.z))) * 9.0f;
            float3 refractedTrack = drawControlCenterContent(pt + shift, glassBase, u);

            float3 pearl = float3(0.99f, 0.995f, 1.00f) * (0.93f + 0.09f * alignTop);
            float3 crystal = refractedTrack * 1.10f + float3(1.0f) * spec * 0.85f;
            float3 thumbCol = mix(pearl + float3(0.08f) * spec, crystal, motion * 0.88f);
            col = mix(col, thumbCol, mask);
        }
    }

    return col;
}

// ---------------------------------------------------------------------------
// Vertex & Fragment Shaders (Single Draw Call: Full-Retina Optics + SF Pro UI)
// ---------------------------------------------------------------------------

struct VertexOut {
    float4 pos [[position]];
    float2 pt;
    float2 local;
    float2 halfSize [[flat]];
    float4 color [[flat]];
    float3 params [[flat]];
    uint kind [[flat]];
};

vertex VertexOut vs_main(uint vid [[vertex_id]],
                         constant Uniforms &u [[buffer(0)]],
                         device const Quad *quads [[buffer(2)]]) {
    constexpr float2 corners[6] = {
        float2(-1.0f, -1.0f), float2( 1.0f, -1.0f), float2( 1.0f,  1.0f),
        float2(-1.0f, -1.0f), float2( 1.0f,  1.0f), float2(-1.0f,  1.0f)
    };
    Quad q = quads[vid / 6u];
    float2 c = corners[vid % 6u];
    float2 hs = q.rect.zw * 0.5f;
    float2 pt = q.rect.xy + c * hs;

    VertexOut v;
    v.pos = float4(pt.x * (2.0f / max(u.viewport.x, 1.0f)) - 1.0f,
                   1.0f - pt.y * (2.0f / max(u.viewport.y, 1.0f)), 0.0f, 1.0f);
    v.pt = pt;
    v.local = c;
    v.halfSize = hs;
    v.kind = uint(q.col0.x + 0.5f);
    v.color = float4(q.col0.yzw, q.col1.x);
    v.params = q.col1.yzw;
    return v;
}

fragment float4 fs_main(VertexOut v [[stage_in]],
                        constant Uniforms &u [[buffer(0)]],
                        device const Shape *shapes [[buffer(1)]],
                        device const float *atlas [[buffer(3)]],
                        device const BgGlyph *bgGlyphs [[buffer(4)]],
                        device const half4 *blur1 [[buffer(6)]],
                        device const half4 *blur2 [[buffer(7)]],
                        device const half4 *blur3 [[buffer(8)]],
                        device const half4 *blur4 [[buffer(9)]]) {
    // Foreground SF Pro text glyph (with delicate legibility drop-shadow on light ink!)
    if (v.kind == 1u) {
        float2 uv01 = v.local * 0.5f + 0.5f;
        uint slot = uint(v.params.x + 0.5f);
        float cov = sampleAtlas(atlas, uv01, slot);
        bool lightInk = (v.color.r + v.color.g + v.color.b) > 1.8f;
        if (lightInk) {
            float sh = sampleAtlas(atlas, uv01 - float2(0.0f, 0.032f), slot) * 0.34f;
            float a = clamp(cov + sh * (1.0f - cov), 0.0f, 1.0f);
            float3 rgb = mix(float3(0.02f, 0.04f, 0.09f), v.color.rgb, cov / max(a, 1e-4f));
            return float4(rgb, v.color.a * a);
        }
        return float4(v.color.rgb, v.color.a * cov);
    }

    // Foreground crisp SDF vector icon
    if (v.kind == 2u) {
        float d = iconSDF(v.local, int(v.params.x + 0.5f));
        float aa = max(0.055f, length(dfdx(v.local)) * 0.85f);
        float a = 1.0f - smoothstep(-aa, aa, d);
        return float4(v.color.rgb, v.color.a * a);
    }

    // -----------------------------------------------------------------------
    // QUAD_SCREEN (kind == 0): Full-Retina Physically Based Liquid Glass Scene
    // -----------------------------------------------------------------------
    float2 pt = v.pt;
    float3 sharpBg = evalBackground(pt, u, bgGlyphs, atlas);
    float3 col = sharpBg;

    // 1. Evaluate Layer A SDF (Draggable Liquid Droplets + Floating Apple UI Glass)
    FieldHit hit = evalLayerA(pt, u, shapes);

    // 2. Soft Ambient Drop Shadow + Subtle Transmitted Caustic Glow Outside Glass
    if (hit.sd > -1.0f && hit.sd < 48.0f) {
        float sdSh = evalLayerADistOnly(pt - float2(0.0f, 8.0f), u, shapes);
        float ambientShadow = exp(-max(0.0f, sdSh) * 0.072f);
        float tightShadow = exp(-max(0.0f, hit.sd) * 0.28f);
        float bgLuma = dot(sharpBg, float3(0.2126f, 0.7152f, 0.0722f));
        float shAlpha = mix(0.32f, 0.16f, bgLuma);
        col *= (1.0f - (ambientShadow * 0.72f + tightShadow * 0.28f) * shAlpha);

        // Subtle transmitted caustic light pooling right below the bottom-right rim!
        float2 lightDir = normalize(float2(-0.66f, -0.75f) + (u.mouse.zw - 0.5f) * 0.48f);
        float sdCaustic = evalLayerADistOnly(pt - lightDir * 5.0f, u, shapes);
        if (hit.sd > 0.0f && hit.sd < 14.0f && sdCaustic < hit.sd) {
            float caust = exp(-hit.sd * 0.26f) * smoothstep(0.0f, 3.0f, hit.sd - sdCaustic);
            col += (sharpBg * 0.45f + float3(0.14f, 0.17f, 0.22f)) * caust * 0.34f;
        }
    }

    // 3. Inside Layer A Liquid Glass: compute smooth C2 gradient & physical optical shade
    if (hit.sd < 1.25f) {
        const float eps = 0.75f;
        float2 grad = float2(
            evalLayerADistOnly(pt + float2(eps, 0.0f), u, shapes) -
            evalLayerADistOnly(pt - float2(eps, 0.0f), u, shapes),
            evalLayerADistOnly(pt + float2(0.0f, eps), u, shapes) -
            evalLayerADistOnly(pt - float2(0.0f, eps), u, shapes)
        );
        float2 n2d = normalize(grad + float2(1e-6f));

        float3 glassCol = shadeGlassOptical(
            pt, hit.sd, n2d, hit.bevelW, hit.dome, hit.press,
            hit.isDroplet, hit.isPanel, hit.minHalf, sharpBg,
            u, bgGlyphs, atlas, blur1, blur2, blur3, blur4
        );
        float aa = max(0.65f, length(dfdx(pt)) * 0.75f);
        float coverage = 1.0f - smoothstep(-aa, aa, hit.sd);
        col = mix(col, glassCol, coverage);
    }

    // 4. In-Glass UI Surfaces (Tab Bar icons, Toggle tracks, Slider tracks, Media player art)
    float3 glassBase = col;
    col = drawInGlassUI(pt, col, u);

    // 5. Layer B Elevated Micro-Glass Controls (Magnifying Tab Bubble, Slider & Toggle Droplets)
    col = applyLayerB(pt, glassBase, col, u, shapes);

    // Soft photographic highlight rolloff so specular rims gleam without harsh clipping
    col = clamp(col, 0.0f, 1.0f);
    return float4(col, 1.0f);
}
