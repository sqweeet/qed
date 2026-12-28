// One full-screen triangle. Each pixel looks up its cell, so a frame costs the
// same whether the screen is empty or full. Embedded so the app is one file.
const char *term_shader(void) {
    return R"metal(
#include <metal_stdlib>
using namespace metal;

// Matches View.uniforms and View.cell in view.qed.
struct Frame {
    float width, height, cellW, cellH, cols, rows, left, top;
    float paper, alpha, cursorX, cursorY, shape, cursorInk, cursorText, under;
    float thick, strike, barTop, barLength, barAlpha, scale, span, unused;
};
struct Cell { float glyph, ink, paper, marks, tint; };

vertex float4 cover(uint id [[vertex_id]]) {
    return float4(id == 1 ? 3 : -1, id == 2 ? 3 : -1, 0, 1);
}

float3 rgb(float packed) {
    uint c = uint(packed);
    return float3(c >> 16, (c >> 8) & 255, c & 255) / 255.0f;
}

float line(float y, float top, float thick) { return y >= top && y < top + thick; }

float underline(uint kind, float2 p, constant Frame &f) {
    float t = f.thick;
    float y = min(f.under, f.cellH - t);
    if (kind == 1) return line(p.y, y, t);
    if (kind == 2) {
        float top = min(y, f.cellH - 3 * t);
        return line(p.y, top, t) + line(p.y, top + 2 * t, t);
    }
    if (kind == 3) {
        // One full wave per cell keeps the curl continuous between columns.
        float swing = max(t, f.cellW * 0.11f);
        float mid = min(y + t * 0.5f, f.cellH - swing - t * 0.5f);
        float phase = p.x / f.cellW * 2 * M_PI_F;
        float slope = swing * 2 * M_PI_F / f.cellW * cos(phase);
        float d = abs(p.y - mid - swing * sin(phase)) / sqrt(1 + slope * slope);
        return saturate(t * 0.5f + 0.5f - d);
    }
    if (kind == 4) return line(p.y, y, t) * (fmod(floor(p.x / t), 2.0f) == 0);
    return line(p.y, y, t) * (fract(p.x / f.cellW * 2 + 0.25f) < 0.6f);
}

float4 over(float4 below, float3 ink, float a) { return float4(ink * a, a) + below * (1 - a); }

fragment float4 screen(float4 at [[position]], device const Cell *cells [[buffer(0)]],
                       constant Frame &f [[buffer(1)]], device const uchar4 *atlas [[buffer(2)]],
                       device const uchar4 *photos [[buffer(3)]]) {
    float2 size = float2(f.cellW, f.cellH);
    float2 q = at.xy - float2(f.left, f.top);
    float2 id = floor(q / size);
    float4 color = float4(rgb(f.paper) * f.alpha, f.alpha);
    if (all(id >= 0) && id.x < f.cols && id.y < f.rows) {
        float2 p = q - id * size;
        Cell c = cells[uint(id.y) * uint(f.cols) + uint(id.x)];
        uint marks = uint(c.marks);
        if (marks == 64) {
            uint2 tile = uint2(c.ink, c.paper);
            uint2 xy = min(uint2(p / size * float2(tile)), tile - 1);
            uint offset = uint(c.glyph) + xy.y * uint(c.tint) + xy.x;
            float4 photo = float4(photos[offset]) / 255.0f;
            color = photo + color * (1 - photo.a);
            c.glyph = 0;
            c.paper = -1;
        }
        float3 ink = rgb(c.ink);
        float3 tint = rgb(c.tint);
        if (c.paper >= 0) color = float4(rgb(c.paper), 1);
        bool here = id.y == f.cursorY && id.x >= f.cursorX && id.x < f.cursorX + f.span;
        if (here && f.shape == 1) {
            color = float4(rgb(f.cursorInk), 1);
            ink = tint = rgb(f.cursorText);
        }
        if (marks & 7) color = over(color, tint, saturate(underline(marks & 7, p, f)));
        if (c.glyph > 0) {
            uint2 texel = uint2(p);
            uint i = (uint(c.glyph) - 1) * uint(f.cellW * f.cellH) + texel.y * uint(f.cellW) + texel.x;
            float4 g = float4(atlas[i]) / 255.0f;
            color = marks & 32 ? g + color * (1 - g.a) : over(color, ink, g.a);
        }
        if (marks & 8) color = over(color, ink, line(p.y, f.strike, f.thick));
        if (marks & 16) color = over(color, ink, line(p.y, 0, f.thick));
        if (here) {
            float w = max(1.0f, round(f.scale));
            float x = p.x + (id.x - f.cursorX) * f.cellW;
            float a = 0;
            if (f.shape == 2) a = x < w * 1.5f;
            if (f.shape == 3) a = p.y >= f.cellH - w * 2;
            if (f.shape == 4) a = x < w || x >= f.span * f.cellW - w || p.y < w || p.y >= f.cellH - w;
            color = over(color, rgb(f.cursorInk), a);
        }
    }
    if (f.barAlpha > 0) {
        float r = 1.5f * f.scale;
        float2 b = float2(f.width - 4 * f.scale, clamp(at.y, f.barTop + r, f.barTop + f.barLength - r));
        color = over(color, float3(0.55f), f.barAlpha * saturate(r + 0.5f - distance(at.xy, b)));
    }
    return color;
}
)metal";
}
