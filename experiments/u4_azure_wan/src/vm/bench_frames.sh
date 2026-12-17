#!/usr/bin/env bash
# U4: verifier speed on identical frames (generated once by U4Net frames), Java then Rust, one JVM per file.
#   ./bench_frames.sh <out.jsonl> [java warm-up passes] [timed passes]
# Runs from the bundle folder on Linux and under Git Bash on Windows; prints one JSON line per (file, impl).
set -u
cd "$(dirname "$0")" || exit 1
OUT="${1:-out/bench_frames.jsonl}"
WARM="${2:-30}"
REPS="${3:-15}"
JAVA="${JAVA:-java}"
case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) EXE='.exe' ;; *) EXE='' ;; esac
VER="${VERIFIER:-out/verifier$EXE}"
mkdir -p "$(dirname "$OUT")"
: > "$OUT"
for f in frames/*.frames; do
  name=$(basename "$f" .frames)
  j=$("$JAVA" -Xms256m -Xmx1536m -cp u3.jar StandaloneVerifier bench "$f" "$WARM" "$REPS" | tr -d '\r')
  printf '{"file":"%s","warm":%s,"reps":%s,"result":%s}\n' "$name" "$WARM" "$REPS" "$j" >> "$OUT"
  r=$("$VER" bench "$f" 1 "$REPS" | tr -d '\r')
  printf '{"file":"%s","warm":1,"reps":%s,"result":%s}\n' "$name" "$REPS" "$r" >> "$OUT"
  echo "bench $name done"
done
echo "BENCH_FRAMES DONE $(wc -l < "$OUT") lines"
