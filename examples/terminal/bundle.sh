#!/bin/sh
# Build Lemma.app next to this script. Usage: bundle.sh [path to qedc]
set -eu
qedc=${1:-qedc}
case $qedc in */*) qedc=$(cd "$(dirname "$qedc")" && pwd)/$(basename "$qedc") ;; esac
cd "$(dirname "$0")"
app=build/Lemma.app
mkdir -p "$app/Contents/MacOS"
"$qedc" build -o "$app/Contents/MacOS/lemma"
cat > "$app/Contents/Info.plist" <<'PLIST'
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleName</key><string>Lemma</string>
    <key>CFBundleIdentifier</key><string>dev.qed.lemma</string>
    <key>CFBundleExecutable</key><string>lemma</string>
    <key>CFBundlePackageType</key><string>APPL</string>
    <key>CFBundleShortVersionString</key><string>0.1.0</string>
    <key>CFBundleVersion</key><string>1</string>
    <key>LSMinimumSystemVersion</key><string>13.0</string>
    <key>NSHighResolutionCapable</key><true/>
</dict>
</plist>
PLIST
codesign --force --sign - "$app"
echo "Built $PWD/$app"
