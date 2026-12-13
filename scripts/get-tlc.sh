#!/usr/bin/env bash
# Download the TLA+ tools (TLC) into tools/.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VERSION="${TLA_VERSION:-v1.8.0}"
mkdir -p "$ROOT/tools"
curl -fsSL -o "$ROOT/tools/tla2tools.jar" \
  "https://github.com/tlaplus/tlaplus/releases/download/$VERSION/tla2tools.jar"
echo "tools/tla2tools.jar ($VERSION)"
