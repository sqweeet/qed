# Liquid Glass

Physically based Apple Liquid Glass material & interactive UI showcase written in QED and Metal.

The spring physics, volume-preserving jelly deformation, layout, hit-testing, and GPU command packing are QED code that passes strict formal verification (`qedc verify --strict`). A multi-pass Metal shader runs real optical refraction, 5-band spectral chromatic dispersion, a 4-level Dual Kawase frosted blur pyramid, C2 cubic smooth-min liquid fusion, adaptive vibrancy, and dual Fresnel specular rim lighting at full Retina sharpness.

Run from the repository root on Apple Silicon with macOS 13+ and the macOS SDK:

```sh
qedc run examples/liquid_glass/main.qed
qedc run examples/liquid_glass/main.qed -- --frames 120
qedc run examples/liquid_glass/main.qed -- --shot liquid_glass.ppm --scene tahoe --material clear --merge
```

## Features

- **Physical Optical Refraction**: Apple G2-continuous squircle SDFs, convex squircle bevel heightfields (`h(x) = (1 - (1 - x)^4)^(1/4)`), and Snell's law refraction over live animated wallpapers and crisp SF Pro background typography.
- **5-Band Spectral Dispersion**: Smooth five-wavelength chromatic dispersion (Red, Amber, Green, Cyan, Violet) along curved glass bevels without harsh RGB stripes.
- **4-Level Dual Kawase Frosted Blur**: GPU compute pyramid (`960×600` down to `60×38`) blended continuously with full-Retina sharp evaluation for Clear, Regular, Dark, and Tinted materials.
- **Cubic Smooth-Min Liquid Merging**: Dragging floating glass capsules and orbs together (or near UI bars) smoothly melts them with C2-continuous normals and specular highlights across the liquid meniscus bridge.
- **Tactile iOS 26 / macOS Tahoe Controls**:
  - Floating bottom Tab Bar (`Lens`, `Merge`, `Optics`, `Media`) with a lifted magnifying glass bubble that stretches with velocity and refracts the vector icons beneath it.
  - Collapsible `Liquid Optics` Control Center with morphing Liquid Glass toggles and sliders whose thumbs expand into clear refractive droplets while dragged.
  - Interactive Media Player card with animated equalizer spectrum, scrubber, and volume slider.
  - Second-order damped spring kinematics with velocity-driven squash-and-stretch and soft elastic edge bounce.

## Controls

| Input | Action |
| --- | --- |
| Drag pill / orb | Move glass lenses with elastic jelly deformation; bring two together to fuse them. |
| Click empty space | Glide the nearest glass droplet smoothly to the pointer with an optical surface ripple. |
| Top-left pill | Switch background scene: `Tahoe`, `Studio` (Light), `Midnight` (Dark), `Grid` (Optical Lab). |
| Top-right pill | Switch glass material preset: `Clear`, `Regular`, `Dark`, `Tinted`. |
| Sliders / Reset icons | Toggle the `Liquid Optics` Control Center or reset all optics and droplet positions. |
| Bottom Tab Bar | Click or drag-scrub across `Lens`, `Merge`, `Optics`, and `Media`. |
| Esc or Cmd-W | Close the window. |

## Architecture

| File | Role |
| --- | --- |
| [main.qed](main.qed) | CLI flags (`--frames`, `--shot`, `--scene`, `--material`, `--tab`, `--merge`), render loop, PPM capture, and strict tests. |
| [physics.qed](physics.qed) | Damped 1D/2D harmonic springs, volume-preserving squash & stretch, inertial glide, and soft rebounds. |
| [state.qed](state.qed) | Optical presets, wallpaper/material/tab state, droplet orbits, and animation springs. |
| [ui.qed](ui.qed) | Responsive virtual layout geometry, hit-testing, and pointer/drag handling. |
| [render.qed](render.qed) | Metal pipeline setup, compute/render dispatch, uniform/shape/glyph buffer packing. |
| [glass.metal](glass.metal) | Wallpapers, 13-tap Dual Kawase blur compute passes, physical Liquid Glass optical solver, and vector icons. |
| [font.m](font.m) | Startup CoreText rasterization of macOS SF Pro (Medium + Semibold, ASCII + Cyrillic). |

## Checks

```sh
qedc verify examples/liquid_glass/main.qed --strict
qedc test examples/liquid_glass/main.qed --strict
```
