#include <metal_stdlib>
using namespace metal;

// The command stream matches Canvas.quad in draw.qed.
struct Command { float4 rect, style, detail; };
struct Frame { float width, time; float2 camera; float scale, sea; };
struct Vertex {
    float4 pos [[position]];
    float2 local;
    float2 halfSize [[flat]];
    float4 tint [[flat]];
    float3 info [[flat]];
    uint kind [[flat]];
};

vertex Vertex place(uint id [[vertex_id]], device const Command *commands [[buffer(0)]],
                   constant Frame &frame [[buffer(1)]]) {
    constexpr float2 corner[] = {{-1,-1},{1,-1},{1,1},{-1,-1},{1,1},{-1,1}};
    Command c = commands[id / 6];
    Vertex v;
    v.kind = uint(c.style.x);
    v.info = float3(c.style.w, c.detail.xy);
    v.halfSize = c.rect.zw * 0.5f;
    v.local = corner[id % 6] * (v.halfSize + (v.kind >= 3 && v.kind != 5 ? 1.0f : 0.0f));
    float2 axis = float2(1,0);
    if (v.kind == 2) axis = float2(cos(v.info.x), sin(v.info.x));
    if (v.kind == 6) axis = v.info.xy;
    float2 pixel = c.rect.xy + v.local.x * axis + v.local.y * float2(-axis.y,axis.x);
    v.pos = float4(pixel * float2(2.0f / frame.width, -0.0025f) + float2(-1,1), 0, 1);
    uint rgb = uint(c.style.y);
    v.tint = float4(float3(rgb >> 16, (rgb >> 8) & 255, rgb & 255) / 255.0f, c.style.z);
    return v;
}

float hash(float2 p) {
    float3 v = fract(p.xyx * float3(0.1031f,0.1030f,0.0973f));
    v += dot(v, v.yzx + 33.33f);
    return fract((v.x + v.y) * v.z);
}

float noise(float2 p, float2 tiles) {
    float2 cell = floor(p);
    float2 a = fract(p);
    a = a * a * (3.0f - 2.0f * a);
    float2 lo = cell - tiles * floor(cell / tiles);
    float2 hi = lo + 1.0f;
    hi -= tiles * step(tiles,hi);
    return mix(mix(hash(lo),hash(float2(hi.x,lo.y)),a.x),
               mix(hash(float2(lo.x,hi.y)),hash(hi),a.x),a.y);
}

// Both the caustics and the plankton repeat at the seams of the habitat.
float3 sea(float2 local, float2 uv, constant Frame &f) {
    float2 world = f.camera + local / f.scale;
    float t = f.time * 0.16f;
    float2 tile = float2(10,6);
    float2 p = world / 384.0f;
    float a = noise(p + float2(0,t * 0.22f),tile);
    float b = noise(p * 2 + a + float2(t * 0.35f,0),tile * 2);
    float c = noise(p * 5 + float2(b,a) * 2 - t * 0.3f,tile * 5);
    float caustic = abs(c * 0.45f + b * 0.55f - 0.50f);
    float3 water = mix(float3(0.008,0.039,0.094),float3(0.014,0.235,0.266),
                       saturate(a * 0.75f + b * 0.38f - 0.14f));
    water += float3(0.04,0.225,0.206) * (0.35f * c + 0.16f * exp(-caustic * 38)) * b;
    float2 grid = (world / 24.0f) + float2(t * 0.5f, -t * 0.4f);
    float seed = hash(floor(grid) - floor(grid / float2(160,96)) * float2(160,96));
    float2 mote = fract(grid) - 0.2f - 0.6f * fract(seed * float2(17,93));
    float dust = exp(-dot(mote,mote) * 540.0f) * seed * seed;
    water += float3(0.37,0.68,0.83) * dust * (0.36f + 0.2f * sin(t * 7 + seed * 60));
    return water * (1.13f - 0.27f * dot(uv,uv) - 0.24f * smoothstep(0.62f,1.0f,abs(uv.y)));
}

float mask(float d, float aa) {
    return 1.0f - smoothstep(-aa,aa,d);
}

float ellipse(float2 p, float2 center, float2 radii) {
    return (length((p - center) / radii) - 1.0f) * min(radii.x,radii.y);
}

// Body, forked tail, two translucent fins, eyes and markings share the same
// travelling wave. Hue and the markings are inherited by each lineage.
float4 swimmer(float2 p, float phase, float gene, float pulse, float aa) {
    bool hunter = gene >= 2.0f;
    float hue = hunter ? gene - 2.0f : gene;
    float3 pigment = hunter ? mix(float3(1,0.21,0.29), float3(1,0.67,0.20),hue)
                            : mix(float3(0.22,0.57,1),float3(0.26,1,0.70),hue);
    float3 shine = mix(pigment, float3(1,1,0.93), 0.71f);
    float drift = sin(phase - 3.6f * p.x);
    float glow = exp(-dot(p,p) * 5.8f) * (1-smoothstep(0.35f,0.65f,abs(p.y)));
    p.y += drift * (0.015f + 0.22f * pow(saturate(-p.x),1.65f));
    float2 q = float2(p.x,abs(p.y));
    float t = saturate((q.x + 0.50f) / 1.26f);
    float depth = (hunter ? 0.25f : 0.22f) * sqrt(max(0.0f,4.0f*t*(1-t))) * (0.32f + 1.08f*t);
    float body = max(q.y - depth, max(-0.51f-q.x, q.x-0.76f));
    float tail = max(abs(q.y + (q.x + 0.47f)*0.47f) - 0.090f, abs(q.x + 0.64f) - 0.207f);
    tail = max(tail, -q.x - 0.655f - q.y * 0.91f);
    float2 wing = float2(q.x + q.y * 0.9f,q.y);
    float fin = ellipse(wing, float2(0.22f,0.216f),float2(0.096f,0.19f + 0.034f * drift));
    if (hunter) fin = min(fin,ellipse(wing,float2(-0.13f,0.13f),float2(0.062f,0.13f)));
    float outline = mask(min(fin,tail),aa);
    float fill = mask(body,aa);
    float light = 0.45f + 0.4f*t + 0.29f*exp(-38.0f*q.y*q.y) + pulse * 0.28f;
    float bands = sin(24.0f * (q.x - q.y * 0.55f) + hue * 6.28f);
    light -= smoothstep(0.10f,0.90f,bands) * (hunter ? 0.35f : 0.14f) * (1-smoothstep(0.17f,0.45f,q.x));
    float3 color = mix(pigment * (0.87f + q.y),pigment * light,fill);
    color = mix(color,shine,fill * 0.72f * mask(abs(q.y - 0.024f) - 0.017f,aa));
    float eye = length(q - float2(0.462f,0.112f));
    color = mix(color,shine,mask(eye - 0.081f,aa));
    color = mix(color,float3(0.01,0.055,0.095),mask(eye - 0.054f,aa));
    color += mask(length(q - float2(0.48f,0.098f)) - 0.018f,aa);
    float alpha = max(fill, max(outline * 0.78f,glow * (0.20f + 0.42f * pulse)));
    return float4(color,alpha);
}

float letter(device const float *atlas, float2 uv, uint code) {
    float2 p = clamp((uv + 1.0f) * 32.0f - 0.5f,0.0f,62.99f);
    uint i = 192 + code * 4096 + uint(p.y) * 64 + uint(p.x);
    float2 w = fract(p);
    return mix(mix(atlas[i],atlas[i+1],w.x),mix(atlas[i+64],atlas[i+65],w.x),w.y);
}

fragment float4 paint(Vertex v [[stage_in]], constant Frame &frame [[buffer(1)]],
                      device const float *atlas [[buffer(2)]]) {
    float2 p = v.local;
    float2 uv = p / v.halfSize;
    float aa = max(0.28f,length(dfdx(p)) * 0.64f);
    float4 tint = v.tint;
    switch (v.kind) {
    case 0: return float4(sea(p,uv,frame),1);
    case 1: {
        float r = length(uv);
        float light = 0.85f + 0.15f*sin(frame.time * 2 + v.info.x);
        return float4(mix(float3(0.62,0.98,0.21),float3(1,1,0.69),exp(-r*r*29)),
                      light * (0.83f * mask(r-0.245f,aa/v.halfSize.x) + 0.33f * exp(-r*r*5)));
    }
    case 2: return swimmer(p / v.halfSize.x, frame.time * 10.0f + v.info.z,
                           v.info.y, 1.0f-tint.a, aa / v.halfSize.x);
    case 4: tint.a *= mask(abs(length(p) - v.halfSize.x) - v.info.x * 0.5f,aa); break;
    case 5: tint.a *= letter(atlas,uv,uint(v.info.x)); break;
    case 7: tint.a *= mask(max(abs(p.y) + 0.59f*p.x - 0.6f*v.halfSize.y,-p.x-v.halfSize.x),aa); break;
    default: {
        float radius = v.kind == 6 ? v.halfSize.y : v.info.x;
        float2 d = abs(p) - v.halfSize + radius;
        tint.a *= mask(length(max(d,0.0f)) + min(0.0f,max(d.x,d.y)) - radius,aa);
    }
    }
    return tint;
}
