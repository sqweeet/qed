use super::*;

#[test]
fn lemma_displays_inline_images_through_the_pty() {
    let dir = TestDir(temp_test_dir("lemma_images"));
    let binary = dir.0.join("lemma");
    let built = Command::new(env!("CARGO_BIN_EXE_qedc"))
        .args(["build", "examples/terminal/main.qed", "--strict", "-o"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");

    // Exercise the local file sender with a PNG large enough to need chunks.
    let transfer = Command::new(&binary)
        .args(["--image", "examples/terminal/preview.png"])
        .output()
        .unwrap();
    assert!(transfer.status.success());
    assert!(transfer.stdout.starts_with(b"\x1b_Ga=T,f=100,q=2,m=1;"));
    let last = b"\x1b_Gm=0;";
    assert!(transfer.stdout.windows(last.len()).any(|s| s == last));

    // A 2x2 RGB PNG (red, green / blue, white), then a zlib-compressed
    // RGBA pixel. Check interior points, independent of the installed font.
    let command = concat!(
        "printf '%s' '\x1b]1337;File=inline=1;width=8;height=4:",
        "iVBORw0KGgoAAAANSUhEUgAAAAIAAAACCAIAAAD91JpzAAAAEklEQVR4nGP4z8DAAMIM/4EAAB/uBfsL2WiLAAAAAElFTkSuQmCC\x07",
        "\r\n\x1b_Ga=T,f=32,o=z,s=1,v=1,c=2,r=2,m=1;eJz7z8Dw\x1b\\",
        "\x1b_Gm=0;HwAE/wH/\x1b\\'"
    );
    let ppm = dir.0.join("view.ppm");
    let result = Command::new(&binary)
        .arg("--shot")
        .arg(&ppm)
        .arg(command)
        .env("HOME", &dir.0)
        .env_remove("XDG_CONFIG_HOME")
        .env("SHELL", "/bin/sh")
        .output()
        .unwrap();
    if result.status.code() == Some(1) && result.stdout == b"no Metal device available\n" {
        return;
    }
    assert!(result.status.success(), "{result:?}");
    let image = fs::read(ppm).unwrap();
    let start = image.iter().position(|&x| x == b'\n').unwrap() + 1;
    let mut header = std::str::from_utf8(&image[..start]).unwrap().split_whitespace();
    assert_eq!(header.next(), Some("P6"));
    let width: usize = header.next().unwrap().parse().unwrap();
    let height: usize = header.next().unwrap().parse().unwrap();
    let sample = |col: usize, row: usize| {
        let x = 4 + col * ((width - 8) / 100);
        let y = 4 + row * ((height - 8) / 30);
        let i = start + (y * width + x) * 3;
        &image[i..i + 3]
    };
    assert_eq!(sample(1, 1), [255, 0, 0]);
    assert_eq!(sample(7, 1), [0, 255, 0]);
    assert_eq!(sample(1, 3), [0, 0, 255]);
    assert_eq!(sample(7, 3), [255, 255, 255]);
    assert_eq!(sample(1, 5), [255, 0, 0]);
}
