# Path tracer

Renders an OBJ scene with soft shadows, mirrors and glass, and writes a PNG packed by the compressor of [the gzip example](../gzip/README.md).

```sh
qedc run examples/raytracer/main.qed -lm -- examples/raytracer/room.obj room.png 320 320 128
qedc test examples/raytracer/render.qed -lm
```

The arguments are the scene, the image, and optionally width, height and samples per pixel. The same arguments give the same bytes on every backend.

| File | Contents |
| --- | --- |
| `vec3.qed` | Points, directions and colors. Passes `--strict`. |
| `obj.qed` | OBJ faces and MTL materials. `Ke` is a lamp, `illum 3` a mirror, `illum 4` and more glass. |
| `bvh.qed` | A tree of boxes built with the surface area heuristic |
| `render.qed` | Path tracing with direct light |
| `png.qed` | Row filters and PNG chunks |

The camera is fixed at `(0, 1, 3.8)` and looks along `-z`. There are no textures and no smooth normals.
