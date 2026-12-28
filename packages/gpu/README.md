# gpu for QED

Run compute kernels and draw triangle lists from QED. The first backend uses Metal on Apple Silicon with macOS 13+ and the macOS SDK. Shaders use Metal Shading Language (MSL). The package links the included Objective-C files and system frameworks through `qed.toml`.

Run these examples from the repository root with `qedc` on your PATH.

```sh
qedc run examples/gpu/compute.qed             # prints 1 4 9 16
qedc run examples/gpu/main.qed                # animated wave, Esc or Cmd-W to close
qedc run examples/gpu/main.qed -- --frames 60
qedc run examples/gpu/binary.qed              # interactive particle disks
qedc run examples/gpu/binary.qed -- --stress --frames 480
qedc run examples/evolution/main.qed         # interactive ecosystem
qedc test packages/gpu/tests.qed --strict     # GPU tests without a window
qedc test examples/gpu/binary.qed --strict    # simulate a click and inspect GPU output
```

## Use in a project

Add a path dependency relative to your project's `qed.toml`. This example assumes a project under `examples/`.

```toml
[dependencies]
gpu = { path = "../../packages/gpu" }
```

Create a device, compile a shader and reuse the same buffer for input and output.

```qed
import gpu;

fn main() -> int {
    let d = gpu.device();
    defer d.close();

    let shader = d.shader_file("square.metal");
    let square = d.compute(shader, "square");
    let values = [1.0, 2.0, 3.0, 4.0];
    let x = d.buffer(values);
    let bindings = [x];
    if !d.dispatch(square, bindings, values.len) || !d.read(x, values) {
        println(d.error());
        return 1;
    }
    println(values[0], values[1], values[2], values[3]);
    return 0;
}
```

Save `square.metal` in the directory where you run `qedc run`.

```metal
#include <metal_stdlib>
using namespace metal;

kernel void square(device float *x [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    x[i] *= x[i];
}
```

## Drawing from a compute buffer

The [wave example](../../examples/gpu/main.qed) creates two pipelines from [one shader file](../../examples/gpu/wave.metal). Each frame it uploads four floats, runs one thread per grid point and draws the mesh. The points stay on the GPU between the two stages.

```qed
if !d.write(uniforms, params) { break; }
if !d.dispatch(wave, bindings, POINTS) { break; }
if !d.draw(surface, mesh, bindings, COLUMNS * ROWS * 6) { break; }
```

| Device method | Behavior |
| --- | --- |
| `shader(source)`, `shader_file(path)` | Compile MSL from a string or a file relative to the working directory. |
| `compute(shader, entry)`, `render(shader, vertex, fragment)` | Build a typed pipeline once and reuse it. |
| `render_alpha(shader, vertex, fragment)` | Composite triangles in draw order using source-over blending. Return straight (unpremultiplied) RGBA from the fragment shader. |
| `buffer(values)`, `zeros(count)` | Allocate a positive number of 32-bit floats. Upload converts QED `float` (64-bit) to Metal `float` (32-bit). |
| `write(buffer, values)`, `read(buffer, values)` | Transfer a whole `float[]` of matching length. Read waits for queued work and converts back to 64-bit. |
| `dispatch(pipeline, buffers, threads)` | Submit exactly `threads` invocations on a one-dimensional grid. |
| `window(title, width, height)`, `poll(window)` | Create an AppKit window in points and pump events on the main thread. Poll returns false on close or error. |
| `set_title(window, title)` | Update an open window's title. Returns false on error. |
| `adopt(window)` | Draw into an `NSWindow` that the application created and handles itself. Its content view needs a `CAMetalLayer`. The device takes over one retain. |
| `discard(surface)` | Release one surface before the device closes. |
| `offscreen(width, height)`, `read_pixels(surface, rgba)` | Draw without a window. Read a rendered surface into a `u8[]` of exactly `width * height * 4` bytes in RGBA order, top row first. |
| `clear_color(r, g, b, a)`, `draw(surface, pipeline, buffers, vertices)` | Clear the surface and draw a triangle list. A window presents automatically and skips the frame if it has nowhere to show it. The default clear color is opaque black. |

The [Evolution example](../../examples/evolution/README.md) batches the water, fish, chart and text into one triangle list. It uses `render_alpha` to draw fins, highlights and glyph coverage over the background.

## Interactive particles

[Binary](../../examples/gpu/binary.qed) runs three [compute kernels](../../examples/gpu/binary.metal) per frame. They update the particles and accumulate their light, blend the new exposure with previous frames, then downsample it for the glow. A single full-screen triangle composites both colors. The host uploads 64 bytes of parameters per frame. All particle state and image buffers stay on the device.

Move the pointer over the window to stir the particles. Click to launch a shockwave. Hold and drag to pull the streams together. Press Esc or Cmd-W to close. The title shows particle count and recent frame rate. The default is 2,097,152 particles. `--stress` raises it to 8,388,608. `--frames N` exits after N frames and prints wall-clock throughput including presentation.

After a successful `d.poll(window)`, read `d.input` for that window. The `x` and `y` values span 0 to 1 inside the content area, starting at the lower left. `width` and `height` are drawable pixels. `inside` requires the window to have focus. `down` tracks the left button inside the window. `pressed` is true for the poll that received a press, even if the button was released before the next frame.

## Lifetime, ordering and errors

- The device owns all resources until `close()`. Register `defer d.close();` immediately. Create resources outside frame loops and reuse them. Handles belong to one device.
- A single queue preserves submission order. Up to three commands can be in flight. `wait()`, `read()` and `read_pixels()` drain the queue and report GPU execution errors. Check `wait()` before exiting a render loop's enclosing function.
- The first error stops further submissions. Check `d.ok()` after setup and print `d.error()` before closing. To retry after failure, create a fresh device.
- The position in a `gpu.Buffer[]` selects `[[buffer(i)]]` for compute or both render stages. Slots 0 through 30 are available. The backend checks required slots and minimum element sizes using Metal reflection. The shader author must keep dynamic indexing within each allocation. QED's strict verifier covers the host code only.
