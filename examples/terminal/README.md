# Lemma

A small GPU terminal for macOS, written from scratch in QED. The parser, screen, scrollback, colors, key encoding, selection and line-drawing shapes are QED code that passes strict verification. Objective-C covers windows, fonts, image decoding and the pseudo-terminal.

![Lemma showing colors, box drawing, emoji and text styles](preview.png)

Run it from the repository root on Apple Silicon with macOS 13+ and the macOS SDK.

```sh
qedc run examples/terminal/main.qed
examples/terminal/bundle.sh             # build examples/terminal/build/Lemma.app
```

If `qedc` is not on your PATH, pass its location to `bundle.sh`. The app opens your login shell. `lemma -e COMMAND` runs a command instead, and `lemma --shot FILE.ppm COMMAND` saves the final screen without opening a window.

## Features

- 24-bit, 256 and 16 colors, all underline styles with their own color, and palette changes from programs
- Wide characters, combining marks, flags and joined emoji, with system fallback fonts
- Box drawing, blocks, Braille and Powerline shapes drawn to the exact cell size
- Native tabs and windows, 10,000 lines of scrollback, and text that rewraps when the window is resized
- Mouse reporting, bracketed paste, synchronized output, clipboard writes (OSC 52) and the disambiguation level of the kitty keyboard protocol
- Ctrl shortcuts that work in any keyboard layout, plus dead keys and input methods
- Inline photos, screenshot paste and file drag-and-drop

It does not have splits, ligatures, search or OSC 8 hyperlinks.

## Photos

In a Lemma shell, run the following from any directory. `$LEMMA` points to the running executable. The command prints an image to the terminal, not a new window.

```sh
"$LEMMA" --image ~/Pictures/photo.jpg
```

For a screenshot, type `"$LEMMA" --image `, press Cmd-V, then Return. Pasting or dropping a file inserts its quoted path. A clipboard image without a file is saved as a private temporary PNG so other CLI tools can use the path too. Lemma leaves that file in the macOS temporary directory after the tab closes.

The sender uses macOS ImageIO (including PNG, JPEG and HEIC). Other programs can use Kitty direct transfers (`t=d`, PNG, RGB and RGBA, including zlib for raw pixels) or iTerm2 `OSC 1337;File=inline=1` with base64 data. Files and shared memory referenced by escape sequences are never opened. Kitty clients should use stream mode, not file transfer or Unicode placeholders.

Photos occupy cells and scroll with them. Text can overwrite tiles. Narrowing the window crops images rather than wrapping pixels. Only static images are shown. The renderer caches up to 64 MiB of pixels across tabs, with 128 image records per tab. Kitty payloads are limited to 24 MiB of base64 and single OSC commands to 8 MiB.

## Controls

| Input | Action |
| --- | --- |
| Cmd-T, Cmd-N, Cmd-W | New tab, new window, close |
| Cmd-1 to Cmd-9 | Switch tabs |
| Cmd-C, Cmd-V, Cmd-A | Copy, paste, select all |
| Cmd-Plus, Cmd-Minus, Cmd-0 | Change or reset the font size |
| Cmd-K | Clear the screen and scrollback |
| Double-click, triple-click | Select a word or a line |
| Cmd-click | Open a link |
| Shift-drag | Select while a program is using the mouse |
| Shift-Page Up, Shift-Page Down | Scroll |

## Settings

Lemma reads your Ghostty config first, from `~/.config/ghostty/` and `~/Library/Application Support/com.mitchellh.ghostty/`, including `config-file` includes and Ghostty's own theme files. Its own file, `~/.config/lemma/config`, overrides those settings. Anything neither file sets uses Ghostty's default text size, line spacing and padding. Cmd-Comma opens it, creating it if needed. Cmd-Shift-Comma reloads everything.

```ini
theme = tokyo-night
font-family = JetBrains Mono
font-size = 14
cursor-style = bar
```

| Key | Default | Values |
| --- | --- | --- |
| `theme` | `lemma` | `lemma`, `ghostty`, `catppuccin`, `tokyo-night`, `paper`, or a Ghostty theme such as `Moonfly` |
| `background`, `foreground`, `cursor-color` | from the theme | `#rrggbb` |
| `font-family` | JetBrains Mono if installed, otherwise the system monospaced font | A family name |
| `font-size`, `line-height` | `13`, `1.0` | 6 to 72, 0.8 to 2 |
| `padding`, `opacity` | `2`, `1.0` | 0 to 100 points, 0.1 to 1 |
| `cursor-style`, `cursor-blink` | `block`, `true` | `block`, `bar`, `underline` |
| `option-as-alt` | `true` | `false` types special characters with Option |
| `copy-on-select` | `false` | `true`, `false` |
| `scrollback` | `10000` | Lines, for new tabs |
| `columns`, `rows` | `100`, `30` | Size of new windows |
| `command` | your shell | A command for new tabs and windows |

These Ghostty names also work: `palette`, `cursor-text`, `selection-background`, `selection-foreground`, `background-opacity`, `cursor-style-blink`, `window-padding-x`, `window-padding-y`, `window-width`, `window-height`, `macos-option-as-alt`, `scrollback-limit` and `adjust-cell-height` with a percentage. For a `light:A,dark:B` theme Lemma uses the dark one. Other keys, including `keybind`, are ignored.

## Code

| Files | Role |
| --- | --- |
| `main.qed` | CLI, interactive loop and offscreen screenshots |
| `app/` | Tabs, events, settings and color schemes |
| `core/` | Terminal state, scrollback, packed cells, byte buffers and Unicode |
| `protocol/` | VT byte stream, CSI, OSC and Kitty graphics commands |
| `input/` | Key and mouse encoding, selection and links |
| `render/` | Cell buffer, glyph atlas, image cache and procedural symbols |
| `native/` | QED bindings, AppKit, pasteboard, CoreText, ImageIO, Metal shader and pseudo-terminal |

The core has no platform dependencies. [Its tests](../../tests/terminal.qed) run on Linux, macOS and Windows, including random input with random resizes.
