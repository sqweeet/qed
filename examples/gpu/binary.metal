#include <metal_stdlib>
using namespace metal;

struct Params {
    float4 frame;   // simulation time, delta, first frame, reserved
    float4 mouse;   // normalized x/y, inside, held
    float4 pulse;   // normalized x/y, time of last click, reserved
    float4 grid;    // simulation width/height, particle count, window aspect
};

struct Grain {
    float2 position;
    float2 velocity;
    float age, lifetime, speed, light;
};

float2 turn(float2 p, float a) {
    float c = cos(a), s = sin(a);
    return float2(c*p.x - s*p.y, s*p.x + c*p.y);
}

float2 perp(float2 p) { return float2(-p.y, p.x); }
float norm2(float2 p) { return dot(p, p); }

uint scramble(uint x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    return x ^ (x >> 16);
}

float random01(thread uint &s) {
    s = scramble(s + 0x9e3779b9u);
    return float(s >> 8) * (1.0 / 16777216.0);
}

float2 extent(float aspect) {
    return float2(max(1.6, aspect), max(1.0, 1.6 / max(aspect, 0.1)));
}

float2 orbit(float t) {
    float a = t * 0.31 + 0.27;
    return turn(float2(0.60 * cos(a), 0.385 * sin(a)), 0.28);
}

float2 project(float2 p) { return turn(p * float2(1, 0.68), -0.41); }
float2 unproject(float2 p) { return turn(p, 0.41) / float2(1, 0.68); }

// Stagger ages on the first frame so both disks are populated immediately.
// Each launch arm has a dense filament surrounded by a diffuse cloud.
Grain launch(uint i, float t, bool first) {
    uint seed = scramble(i ^ (first ? 0u : uint(t * 1000.0)));
    float arm = floor(random01(seed) * 3.0);
    float mist = random01(seed);
    float spread = random01(seed) - 0.5;
    spread += random01(seed) - 0.5;
    spread += random01(seed) - 0.5;
    float lifetime = 4.0 + 4.0 * random01(seed);
    float age = first ? random01(seed) * lifetime : 0;
    float speed = 0.153 + 0.020 * spread + 0.035 * (random01(seed) - 0.5);
    float r = 0.036 + speed * age;
    float phase = arm * 2.094395 + 0.9 * float(i & 1) - 0.43 * (t - age);
    phase += spread * (0.064 + 1.85 * pow(mist, 3.0));
    float birth = t - age;
    phase += 0.18 * sin(4.2 * birth + arm) + 0.068 * cos(8.6 * birth + 2 * arm);
    phase += 3.9 * log((r + 0.068) / 0.104) + 0.25 * sin(0.8 * (t - age) + arm);
    float power = 0.29 + 1.7 * pow(random01(seed), 5.0);
    power += 44.0 * pow(random01(seed), 110.0);
    return {turn(float2(r, 0), phase), float2(0), age, lifetime, speed, power};
}

// Scatter into two fixed-point density channels. The four weights keep a
// moving particle continuous across pixel boundaries, including on Retina.
void scatter(device atomic_uint *hits, uint band, uint width, float2 pixel, float light) {
    uint2 cell = uint2(pixel);
    uint k = (cell.y * width + cell.x) * 2 + band;
    float2 f = fract(pixel);
    float4 w = float4(1-f.x, f.x, 1-f.x, f.x) * float4(1-f.y, 1-f.y, f.y, f.y);
    uint4 energy = uint4(w * light * 512.0 + 0.5);
    atomic_fetch_add_explicit(hits + k, energy.x, memory_order_relaxed);
    atomic_fetch_add_explicit(hits + k + 2, energy.y, memory_order_relaxed);
    atomic_fetch_add_explicit(hits + k + width*2, energy.z, memory_order_relaxed);
    atomic_fetch_add_explicit(hits + k + width*2 + 2, energy.w, memory_order_relaxed);
}

kernel void advance(device Grain *particles [[buffer(0)]], device atomic_uint *hits [[buffer(1)]],
                    constant Params &u [[buffer(4)]], uint i [[thread_position_in_grid]]) {
    float t = u.frame.x, dt = u.frame.y;
    uint band = i & 1;
    float2 center = orbit(t) * (band == 0 ? -1.0 : 1.0);
    float2 view = extent(u.grid.w);
    Grain g = particles[i];
    if (u.frame.z > 0 || g.age >= g.lifetime) g = launch(i, t, u.frame.z > 0);

    float2 p = g.position;
    float r = max(0.0001, length(p));
    float2 world = center + project(p);
    float2 other = unproject(world + center);
    float2 mouse = world - (u.mouse.xy * 2.0 - 1.0) * view;
    float2 shock = world - (u.pulse.xy * 2.0 - 1.0) * view;
    float elapsed = t - u.pulse.z;

    // The orbital update is a rotation, so it doesn't inject radial energy.
    // Integrate a separate damped velocity for tidal forces and user input.
    float2 force = (0.25 * perp(other) - 0.11 * other) / (0.074 + norm2(other));
    force *= smoothstep(0.12, 0.8, r);
    float2 curl = float2(sin(p.y * 6.0 + t), cos(p.x * 7.0 - t * 0.69));
    curl += 0.32 * float2(cos(17.0 * p.y - t), sin(19.0 * p.x + t));
    curl += 0.20 * float2(sin(37.0 * p.y - t), cos(42.0 * p.x - t));
    force += 0.60 * curl * smoothstep(0.08, 0.7, r);
    float pull = u.mouse.z * exp(-4.2 * norm2(mouse)) / (0.016 + norm2(mouse));
    force += unproject((perp(mouse) - 0.55 * mouse) * (0.7 + 3.7 * u.mouse.w) * pull);
    float front = (length(shock) - 1.25 * elapsed) * 15.0;
    float kick = exp(-front * front - 1.9 * elapsed);
    force += unproject(shock * rsqrt(norm2(shock) + 0.002)) * 24.0 * kick;

    g.velocity = (g.velocity + dt * force) * exp(-3.5 * dt);
    g.position = turn(p * (1.0 + dt * g.speed / r), dt * g.speed * 3.9 / (r + 0.068));
    g.position += g.velocity * dt;
    g.age += dt;
    particles[i] = g;

    // Project a corrugated disk so the arms twist through the line of sight.
    float tilt = 0.04 * sin(6.0 * g.position.x + t) * cos(5.0 * g.position.y - t);
    float2 screenPos = center + project(g.position);
    screenPos.y += tilt * smoothstep(0.08, 0.65, r);
    float2 pixel = (screenPos / view * 0.5 + 0.5) * u.grid.xy - 0.5;
    if (all(pixel >= 0.0) && all(pixel < u.grid.xy - 1.0)) {
        float fade = 1.0 - smoothstep(0.61, 1.0, g.age / g.lifetime);
        float light = g.light * fade * (1.0 + 5.0 * kick + 0.9 * length(g.velocity));
        scatter(hits, band, uint(u.grid.x), pixel, light);
    }
}

// A separate dispatch gives every pixel exclusive access to its two counters.
// Read and clear in one pass, then integrate the exposure over real time.
kernel void expose(device uint2 *hits [[buffer(1)]], device float2 *history [[buffer(2)]],
                   constant Params &u [[buffer(4)]], uint i [[thread_position_in_grid]]) {
    float2 current = float2(hits[i]) * (1.0 / 512.0) * (u.grid.x * u.grid.y / u.grid.z);
    hits[i] = 0;
    float keep = u.frame.z > 0 ? 0.0 : exp(-u.frame.y * 14.0);
    history[i] = mix(current, history[i], keep);
}

kernel void downsample(device const float2 *history [[buffer(2)]], device float2 *glow [[buffer(3)]],
                       constant Params &u [[buffer(4)]], uint i [[thread_position_in_grid]]) {
    uint width = uint(u.grid.x);
    uint base = (i / (width / 8) * width + i % (width / 8)) * 8;
    float2 total = 0;
    for (uint y = 0; y < 8; ++y)
        for (uint x = 0; x < 8; ++x) total += history[base + y * width + x];
    glow[i] = total / 64.0;
}

struct Vertex {
    float4 position [[position]];
    float2 uv;
};

vertex Vertex screen(uint i [[vertex_id]]) {
    float2 uv = float2((i << 1) & 2, i & 2);
    return {float4(uv * 2.0 - 1.0, 0, 1), uv};
}

float2 sampleField(device const float2 *image, float2 uv, uint2 size) {
    float2 p = clamp(uv * float2(size) - 0.5, float2(0), float2(size - 1));
    uint2 ij = min(uint2(p), size - 2);
    float2 f = p - float2(ij);
    uint k = ij.y * size.x + ij.x;
    return mix(mix(image[k], image[k+1], f.x), mix(image[k+size.x], image[k+size.x+1], f.x), f.y);
}

float stars(float2 p, float t) {
    float2 uv = p * 43.0;
    uint seed = scramble(as_type<uint>(int(floor(uv.x)))) ^ scramble(as_type<uint>(int(floor(uv.y))) + 741u);
    float dx = random01(seed);
    float2 delta = fract(uv) - 0.2 - 0.6 * float2(dx, random01(seed));
    float d = norm2(delta);
    float peak = pow(random01(seed), 14.0);
    float twinkle = 0.85 + 0.15 * sin(t * 1.5 + float(seed % 359u));
    return twinkle * peak * (exp(-d * 330.0) + 0.1 * exp(-d * 48.0));
}

float core(float2 delta) {
    float d = norm2(delta);
    float ray = exp(-2.2 * abs(delta.x) - 280.0 * abs(delta.y));
    return 0.0024 / (d + 0.000025) + 1.6 * ray * exp(-9.0 * abs(delta.x));
}

fragment float4 light(Vertex v [[stage_in]], device const float2 *history [[buffer(2)]],
                      device const float2 *glow [[buffer(3)]], constant Params &u [[buffer(4)]]) {
    float2 uv = v.uv;
    float2 view = extent(u.grid.w);
    float2 world = (uv * 2.0 - 1.0) * view;
    // Refract the dust at the moving wavefront, including in the dark sky.
    float2 offset = (uv - u.pulse.xy) * 2.0 * view;
    float elapsed = u.frame.x - u.pulse.z;
    float front = length(offset) - elapsed * 1.25;
    float ripple = exp(-abs(front) * 78.0 - elapsed * 2.1);
    uv += offset * ripple * 0.032 / view;
    float2 center = orbit(u.frame.x);
    uint2 size = uint2(u.grid.xy);
    float2 grain = sampleField(history, uv, size);
    float2 fog = sampleField(glow, uv, size/8);
    for (int i = 0; i < 8; ++i) {
        float2 offset = turn(float2(16.0, 0), float(i) * 0.78539816) / u.grid.xy;
        fog += 0.28 * sampleField(glow, uv + offset, size/8);
    }
    float2 flux = 0.20 * grain + 0.015 * fog + float2(core(world + center), core(world - center));
    float3 sky = float3(0.003, 0.005, 0.014) + float3(0.48, 0.71, 1) * (stars(world, u.frame.x) + 0.46 * ripple);
    float3 cold = mix(float3(0.105, 0.12, 1.25), float3(0.035, 0.67, 1.32), smoothstep(0.0, 0.85, flux.x));
    float3 warm = mix(float3(1.25, 0.064, 0.038), float3(1.62, 0.39, 0.019), smoothstep(0.0, 0.9, flux.y));
    float3 rgb = sky + cold * flux.x + warm * flux.y;
    rgb += float3(0.21, 0.18, 0.22) * flux.x * flux.y;
    rgb *= 1.0 - 0.75 * smoothstep(0.28, 1.8, norm2(uv * 2.0 - 1.0));
    return float4(pow(1.0 - exp(-rgb), float3(0.72)), 1);
}
