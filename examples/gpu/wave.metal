#include <metal_stdlib>
using namespace metal;

struct Point {
    float4 position;
    float4 color;
};

struct Vertex {
    float4 position [[position]];
    float3 color;
    float3 bary;
};

float height(float2 p, float t) {
    float a = 3.7 * p.x + 1.7 * p.y - 1.3 * t;
    float b = 4.6 * p.y - 1.1 * p.x + 0.8 * t;
    return 0.24 * sin(a + 0.8 * cos(b)) + 0.17 * sin(b) + 0.06 * sin(2.1 * a + b);
}

// One invocation per point. The vertex stage below reuses shared corners.
kernel void wave(device Point *points [[buffer(0)]], constant float4 &params [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    float t = params.x;
    uint stride = uint(params.y) + 1;
    float2 uv = float2(i % stride, i / stride) / params.yz;
    float2 p = (uv - 0.5) * float2(3.5, 2.35);
    float h = height(p, t);
    float dx = height(p + float2(0.01, 0), t) - h;
    float dz = height(p + float2(0, 0.01), t) - h;
    float3 n = normalize(float3(-dx, 0.01, -dz));

    float angle = -0.39 + 0.18 * sin(0.42 * t);
    float x = p.x * cos(angle) - p.y * sin(angle);
    float z = p.x * sin(angle) + p.y * cos(angle);
    float y = 0.82 * h - 0.55 * z;
    points[i].position = float4(0.44 * x, 0.66 * y, 0.5, 1.0 - 0.065 * z);

    float rim = 1.0 - abs(dot(n, normalize(float3(-0.1, 0.6, 1.0))));
    float shine = pow(saturate(dot(n, normalize(float3(-0.5, 1, -0.4)))), 10.0);
    float shade = 0.27 + 0.73 * saturate(0.5 + 0.5 * n.z + h);
    float3 ink = mix(float3(0.04, 0.87, 0.87), float3(0.42, 0.19, 0.96), smoothstep(0.1, 0.85, uv.x));
    ink = mix(ink, float3(1.0, 0.39, 0.24), smoothstep(0.4, 0.94, uv.x + h));
    points[i].color = float4(ink * shade + 0.47 * shine + 0.24 * rim * rim, 1);
}

vertex Vertex vertex_main(device const Point *points [[buffer(0)]],
                          constant float4 &params [[buffer(1)]], uint id [[vertex_id]]) {
    uint cols = uint(params.y);
    uint cell = id / 6;
    uint base = cell + cell / cols;
    uint offsets[] = {0, 1, cols + 1, cols + 1, 1, cols + 2};
    Point p = points[base + offsets[id % 6]];
    float3 bary = float3(0);
    bary[id % 3] = 1;
    return {p.position, p.color.xyz, bary};
}

fragment float4 fragment_main(Vertex v [[stage_in]]) {
    float3 distance = v.bary / max(fwidth(v.bary), float3(1e-5));
    float edge = min(distance.x, min(distance.y, distance.z));
    float line = 1.0 - smoothstep(0.0, 1.0, edge);
    return float4(v.color * (1.0 - 0.44 * line), 1);
}
