#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

STAGE1="/tmp/oath_stage1"
STAGE2="/tmp/oath_stage2"
STAGE3="/tmp/oath_stage3"
EX_BIN="/tmp/oath_bootstrap_ex"

cleanup() {
    rm -f "$STAGE1" "$STAGE2" "$STAGE3" "$EX_BIN"
}
trap cleanup EXIT

echo "=== Oath 1.0 Self-Hosting Fixed-Point Bootstrap ==="

echo "[1/6] Building Stage 0 (Rust bootstrap compiler)..."
cargo build --release

echo "[2/6] Stage 0 -> Stage 1 (compiling compiler/main.oath to static ELF64)..."
./target/release/oathc build-elf compiler/main.oath -o "$STAGE1"
ls -la "$STAGE1"

echo "[3/6] Stage 1 -> Stage 2 (self-hosting compilation)..."
"$STAGE1" build-elf compiler/main.oath -o "$STAGE2"
ls -la "$STAGE2"

echo "[4/6] Stage 2 -> Stage 3 (fixed-point verification)..."
"$STAGE2" build-elf compiler/main.oath -o "$STAGE3"
ls -la "$STAGE3"

HASH2="$(sha256sum "$STAGE2" | awk '{print $1}')"
HASH3="$(sha256sum "$STAGE3" | awk '{print $1}')"
echo "  stage2 sha256: $HASH2"
echo "  stage3 sha256: $HASH3"

if [ "$HASH2" != "$HASH3" ]; then
    echo "ERROR: Fixed-point bootstrap FAILED (stage2 != stage3)!" >&2
    exit 1
fi
echo "  FIXED POINT ACHIEVED: sha256(stage2) == sha256(stage3)!"

echo "[5/6] Compiling and executing examples with Stage 2..."
check_example() {
    local src="$1"
    local expected="$2"
    "$STAGE2" build-elf "$src" -o "$EX_BIN" >/dev/null
    local got
    got="$("$EX_BIN")"
    if [ "$got" != "$expected" ]; then
        echo "ERROR: Output mismatch for $src" >&2
        echo "Expected:" >&2
        printf '%s\n' "$expected" >&2
        echo "Got:" >&2
        printf '%s\n' "$got" >&2
        exit 1
    fi
    echo "  OK: $src"
}

check_example "examples/bank_account.oath" $'Final balance:\n300\nRemaining headroom:\n200'
check_example "examples/verified_algorithms.oath" $'midpoint(10, 20) =\n15\nnums[2] =\n30\ncount_steps(42) =\n42\ndouble_recursive(21) =\n42'
check_example "examples/binary_search.oath" $'binary_search(42) =\n3\nbinary_search(50) (not found == len 6) =\n6'
check_example "examples/x86_encoder_verified.oath" $'Encoded mov rax, 42 length =\n7\nModRM byte =\n192\nsum_bounded_slice =\n1000'
check_example "examples/modular/main.oath" $'Clamped point sum =\n142'

echo "[6/6] Confirming Stage 2 rejects examples/rejected_underpromise.oath..."
if "$STAGE2" verify examples/rejected_underpromise.oath >/dev/null 2>&1; then
    echo "ERROR: Stage 2 unexpectedly accepted examples/rejected_underpromise.oath!" >&2
    exit 1
fi
echo "  OK: rejected_underpromise.oath properly rejected"

echo "=== Oath 1.0 Bootstrap PASSED ==="
