#!/bin/sh
# Builds Lean's runtime from source without GMP, links Core-K's checker with it
# into one shared library, and checks the Core-K cases through that library
# from a separate host program, the way the extension will load the checker.
#   tests/lean-runtime/build.sh <Lean toolchain> <sources> <output>
# Run from the repository root after `lake build` in lean/. <sources> holds
# lean4-<version>/src (runtime, util, include), mimalloc-<version> and
# libuv-<version> (lean.yml). The runtime's flags follow Lean's
# src/CMakeLists.txt for a Release build, with the default TLS model of a
# library that is loaded later, and its sources src/runtime/CMakeLists.txt:1-36
# without openssl.cpp, which only the Lean package calls. libuv's sources and defines follow its CMakeLists.txt:175-335.
set -eu
# Clang on Windows takes Windows paths alone.
path() { case $(uname -s) in MINGW* | MSYS*) cygpath -m "$1" ;; *) echo "$1" ;; esac; }
mkdir -p "$3/obj" "$3/include/lean"
tc=$(path "$1") out=$(path "$3") here=$(path "$(cd "$(dirname "$0")" && pwd)")
lean_src=$(path "$(echo "$2"/lean4-*/src)")
mi=$(path "$(echo "$2"/mimalloc-*)")
uv=$(path "$(echo "$2"/libuv-*)")
ir=$(path "$PWD/lean/.lake/build/ir")

cc=clang cxx=clang++ target= uv_os= sys_libs= defs= exe=
case $(uname -s) in
  Linux)
    lib=libcorek.so pic=-fPIC
    uv_os="unix/proctitle linux procfs-exepath random-getrandom random-sysctl-linux"
    uv_defs="-D_GNU_SOURCE -D_POSIX_C_SOURCE=200112"
    link="-shared -static-libstdc++ -static-libgcc -Wl,--no-undefined -Wl,--gc-sections"
    sys_libs="-lpthread -ldl -lrt -lm" ;;
  Darwin)
    lib=libcorek.dylib pic=
    target="-isysroot $(xcrun --show-sdk-path) -mmacosx-version-min=11.0"
    uv_os="unix/proctitle bsd-ifaddrs kqueue random-getentropy darwin-proctitle darwin fsevents"
    uv_defs="-D_DARWIN_UNLIMITED_SELECT=1 -D_DARWIN_USE_64_BIT_INODE=1"
    link="-dynamiclib -Wl,-dead_strip"
    sys_libs="-framework CoreFoundation -framework CoreServices" ;;
  MINGW* | MSYS*)
    # LLVM's Windows release has clang-cl alone; the same driver takes GCC's
    # command line by name. MinGW-w64 gives the C and C++ headers and
    # libraries, the Windows SDK icu.h.
    cc="clang-cl --driver-mode=gcc" cxx="clang-cl --driver-mode=g++"
    lib=corek.dll pic= exe=.exe
    sdk=$(path "$(ls -d "/c/Program Files (x86)/Windows Kits/10/Include/"10.* | tail -n 1)")
    target="--target=x86_64-w64-windows-gnu --sysroot=${MINGW:-C:/mingw64}"
    defs="-DLEAN_WINDOWS -DLEAN_WIN_STACK_SIZE=104857600 -DWIN32_LEAN_AND_MEAN"
    uv_defs="-DWIN32_LEAN_AND_MEAN -D_WIN32_WINNT=0x0A00 -D_CRT_DECLARE_NONSTDC_NAMES=0"
    link="-shared -static -Wl,--gc-sections"
    sys_libs="-lpsapi -luser32 -ladvapi32 -liphlpapi -luserenv -lws2_32 -ldbghelp -lole32 -lshell32 -licu -lbcrypt -lpthread" ;;
esac

$cxx --version | head -n 1

# config.h and version.h as the toolchain installed them: LEAN_MIMALLOC, which
# Init and Std were compiled with, and no GMP, which only the runtime reads.
cp "$tc/include/lean/config.h" "$tc/include/lean/version.h" "$out/include/lean/"
cp "$mi/include/mimalloc.h" "$out/include/lean/"
printf '#define LEAN_GITHASH "%s"\n' "$(lean --githash)" > "$out/include/githash.h"

rt_flags="$target -std=c++20 -O3 -DNDEBUG $pic -Wall -Wextra -ffp-contract=off -DLEAN_MULTI_THREAD -DLEAN_BUILD_TYPE=\"Release\" -D__CLANG__ -ULEAN_EXPORTING $defs"
for f in debug thread mpz utf8 object apply exception interrupt memory stackinfo compact init_module io hash \
  byteslice platform alloc allocprof sharecommon stack_overflow process object_ref mpn mutex libuv \
  uv/net_addr uv/event_loop uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal; do
  if [ -n "${sdk:-}" ]; then
    $cxx $rt_flags -I"$lean_src" -I"$lean_src/include" -I"$out/include" -I"$uv/include" \
      -idirafter "$sdk/um" -idirafter "$sdk/shared" -c "$lean_src/runtime/$f.cpp" -o "$out/obj/rt_$(echo $f | tr / _).o"
  else
    $cxx $rt_flags -I"$lean_src" -I"$lean_src/include" -I"$out/include" -I"$uv/include" \
      -c "$lean_src/runtime/$f.cpp" -o "$out/obj/rt_$(echo $f | tr / _).o"
  fi
done
$cxx $target -x c++ -std=c++20 -O3 -DNDEBUG $pic -DMI_SHARED_LIB -DMI_SHARED_LIB_EXPORT -DMI_WIN_NOREDIRECT -DMI_SECURE=0 \
  -Wno-unused-function -Wno-deprecated -I"$mi/include" -c "$mi/src/static.c" -o "$out/obj/rt_mimalloc.o"

uv_common="fs-poll idna inet random strscpy strtok thread-common threadpool timer uv-common uv-data-getter-setters version"
if [ -n "${sdk:-}" ]; then
  uv_files="$uv_common $(for f in async core detect-wakeup dl error fs fs-event getaddrinfo getnameinfo handle \
    loop-watcher pipe thread poll process process-stdio signal snprintf stream tcp tty udp util winapi winsock; do echo win/$f; done)"
else
  uv_files="$uv_common $(for f in async core dl fs getaddrinfo getnameinfo loop-watcher loop pipe poll process \
    random-devurandom signal stream tcp thread tty udp; do echo unix/$f; done) $(for f in $uv_os; do echo unix/${f#unix/}; done)"
  uv_defs="$uv_defs -D_FILE_OFFSET_BITS=64 -D_LARGEFILE_SOURCE"
fi
for f in $uv_files; do
  $cc $target -std=gnu11 -O3 -DNDEBUG $pic -fno-strict-aliasing $uv_defs -I"$uv/include" -I"$uv/src" \
    -c "$uv/src/$f.c" -o "$out/obj/uv_$(echo $f | tr / _).o"
done

# The checker as Lake compiled it to C, with Embed and the C interface.
LEAN_PATH=$(path "$PWD/lean/.lake/build/lib/lean") lean -c "$out/Embed.c" "$here/Embed.lean"
init=$(grep -o 'initialize_[A-Za-z0-9_]*Embed(' "$out/Embed.c" | head -n 1 | tr -d '(')
lean_c="$target -O3 -DNDEBUG $pic -w -I$tc/include"
$cc $lean_c -c "$out/Embed.c" -o "$out/obj/lean_Embed.o"
$cc $lean_c -DEMBED_INIT="$init" -c "$here/wrap.c" -o "$out/obj/wrap.o"
find "$ir/CoreK" -name '*.c' | while read -r f; do
  $cc $lean_c -c "$f" -o "$out/obj/lean_$(echo "${f#"$ir"/}" | tr / _).o"
done

case $(uname -s) in
  Darwin) group_start= group_end= ;;
  *) group_start=-Wl,--start-group group_end=-Wl,--end-group ;;
esac
$cxx $target $link -o "$out/$lib" "$out"/obj/wrap.o "$out"/obj/lean_*.o \
  "$tc/lib/lean/libStd.a" $group_start "$tc/lib/lean/libInit.a" "$out"/obj/rt_*.o $group_end "$out"/obj/uv_*.o $sys_libs
ls -l "$out/$lib"

echo "What $lib loads:"
case $(uname -s) in
  Linux) readelf -d "$out/$lib" | grep NEEDED ;;
  Darwin) otool -L "$out/$lib" ;;
  *) objdump -p "$out/$lib" | grep "DLL Name" ;;
esac
echo "GMP symbols: $(nm "$out/$lib" 2>/dev/null | grep -c -E '__g?mp[nqz]_' || true); \"GNU MP\" strings: $(grep -a -c 'GNU MP' "$out/$lib" || true)"

$cc $target -O2 -o "$out/host$exe" "$here/host.c" $( [ "$(uname -s)" = Linux ] && echo "-ldl -lpthread" )
k=tests/core-k/check
loaded=$out/$lib
[ -z "$exe" ] || loaded=$(cygpath -w "$loaded")
"$out/host$exe" "$loaded" 0 "$k"/accept/*.k
"$out/host$exe" "$loaded" 1 "$k"/reject/*.k
