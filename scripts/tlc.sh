#!/usr/bin/env bash
# Run TLC on one model:  scripts/tlc.sh raft3            (models/raft3.cfg)
# Extra arguments go to TLC, e.g.  scripts/tlc.sh raft3 -workers 2
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
JAR="${TLA2TOOLS:-$ROOT/tools/tla2tools.jar}"
if [ ! -f "$JAR" ]; then
  echo "tla2tools.jar not found: run scripts/get-tlc.sh or set TLA2TOOLS" >&2
  exit 2
fi
model="$1"; shift
cd "$ROOT/models"
exec java -XX:+UseParallelGC ${TLC_JAVA_OPTS:-} \
  -DTLA-Library="$ROOT/spec" \
  -cp "$JAR" tlc2.TLC \
  -config "$model.cfg" \
  -metadir "${TMPDIR:-/tmp}/tlc-states/$model" \
  -workers "${TLC_WORKERS:-auto}" \
  -cleanup \
  "$@" MC.tla
