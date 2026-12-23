# Evolution

Follow families of fish in a simulated pond. Each animal has a neural network that steers it and controls its swimming speed. Grazers eat plankton, hunters eat grazers and both spend energy moving and sensing. Animals die of starvation, predation or old age. A species can go extinct.

Run from the repository root on Apple Silicon with macOS 13+ and the macOS SDK.

```sh
qedc run examples/evolution/main.qed
qedc run examples/evolution/main.qed -- --seed 42 --frames 600
qedc run examples/evolution/main.qed -- --seed 77 --stats 120
```

The default seed is 77. The window opens after 12 simulated seconds so the population chart has initial samples. The stats mode runs from time zero without opening a window or creating a GPU device. It prints counts every ten seconds and at the end.

## Controls

| Control | Action |
| --- | --- |
| Обзор | Click a fish to follow it. When it dies, the camera looks for a surviving child. Click empty water to release the camera or drag to pan. |
| Корм | Click to scatter food. Hold and move to keep feeding. |
| Хищник | Click to introduce a new hunter if there is room. |
| Pause, 1x, 3x, 8x | Stop or change the simulation clock. You can still inspect fish while paused. |
| − and + | Zoom out and in. |
| Заново | Start a new population with the next seed. |
| Esc or Cmd-W | Close the window. |

The chart shows the two population counts over the last minute on a shared scale. The first generation counter is the highest generation reached anywhere in the pond. The inspector shows the selected individual's generation, parent ID if known, energy, age, meals and offspring. Mint indicates positive weights and coral indicates negative weights. Each connection brightens with the magnitude of its current weighted input.

## Model

- [pond.qed](pond.qed) owns pools for 3,072 grazers, 320 hunters and 4,096 food pellets. World edges wrap. Individual IDs survive in the family tree even after a storage slot is reused.
- [life.qed](life.qed) advances the world at 30 fixed ticks per simulated second. It searches a 3×3 neighborhood in a spatial grid for targets and threats. Vision never exceeds one cell width.
- [brain.qed](brain.qed) evaluates 7 inputs, 5 hidden units and 2 outputs per fish. Founders have noisy approach and avoidance reflexes. A parent gives up energy to produce a child. Each of 45 inherited weights has a 16% chance of mutation. Speed, vision and coloring also vary. Selection acts across generations. An individual keeps its weights throughout its life.
- [view.qed](view.qed) handles input and history. QED builds the scene and inspector as a single batch for the [Metal shader](scene.metal). [font.m](font.m) rasterizes the system font once on startup.

## Checks

```sh
qedc test tests/evolution.qed -lm --strict       # portable model tests
qedc verify examples/evolution/main.qed --strict
qedc test examples/evolution/main.qed --strict   # input and Metal readback
```

Strict verification checks QED proof obligations, including bounds on the command slice. Raw pointer indexing, native font code and Metal shaders still need tests. The model tests run independently of the macOS package.
