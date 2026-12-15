#!/bin/sh
set -e
cd "$(dirname "$0")"
CODE=$(cd ../.. && pwd)
BUILD="$CODE/build/experiment_spec_compiler"

if [ -n "${LLVM_PREFIX:-}" ]; then
  LLVM="$LLVM_PREFIX"
elif [ -d "/usr/lib/llvm-19" ]; then
  LLVM="/usr/lib/llvm-19"
elif [ -d "/usr/lib/llvm-20" ]; then
  LLVM="/usr/lib/llvm-20"
elif [ -d "/opt/homebrew/opt/llvm" ]; then
  LLVM="/opt/homebrew/opt/llvm"
else
  echo "Error: could not locate LLVM/MLIR prefix; set LLVM_PREFIX" >&2
  exit 1
fi

CC_BIN=""
CXX_BIN=""
EXTRA_CMAKE=""
if [ "$(uname -s)" = "Darwin" ]; then
  SDK=$(xcrun --show-sdk-path)
  CC_BIN="$LLVM/bin/clang"
  CXX_BIN="$LLVM/bin/clang++"
  EXTRA_CMAKE="-DCMAKE_OSX_SYSROOT=$SDK"
else
  if command -v clang-19 >/dev/null 2>&1 && command -v clang++-19 >/dev/null 2>&1; then
    CC_BIN="clang-19"
    CXX_BIN="clang++-19"
  elif [ -x "$LLVM/bin/clang" ] && [ -x "$LLVM/bin/clang++" ]; then
    CC_BIN="$LLVM/bin/clang"
    CXX_BIN="$LLVM/bin/clang++"
  fi

  # Ubuntu 22.04 may have gcc-12-base without libstdc++-12-dev, causing clang to
  # select GCC 12 and fail to find -lstdc++. Fall back to the newest GCC dir that
  # provides libstdc++ if a default link fails.
  if [ -n "$CXX_BIN" ] && ! echo 'int main(){return 0;}' | "$CXX_BIN" -x c++ - -o /dev/null >/dev/null 2>&1; then
    for gcc_dir in $(ls -d /usr/lib/gcc/*/* 2>/dev/null | sort -Vr); do
      if [ -e "$gcc_dir/libstdc++.so" ] || [ -e "$gcc_dir/libstdc++.a" ]; then
        EXTRA_CMAKE="-DCMAKE_CXX_FLAGS=--gcc-install-dir=$gcc_dir"
        break
      fi
    done
  fi
fi

COMPILERS=""
if [ -n "$CC_BIN" ] && [ -n "$CXX_BIN" ]; then
  COMPILERS="-DCMAKE_C_COMPILER=$CC_BIN -DCMAKE_CXX_COMPILER=$CXX_BIN"
fi

cmake -S . -B "$BUILD" -G Ninja \
  $COMPILERS \
  $EXTRA_CMAKE \
  -DCMAKE_BUILD_TYPE=Release \
  -DMLIR_DIR="$LLVM/lib/cmake/mlir" \
  -DLLVM_DIR="$LLVM/lib/cmake/llvm"
cmake --build "$BUILD" -- -j "${NINJA_JOBS:-4}"
