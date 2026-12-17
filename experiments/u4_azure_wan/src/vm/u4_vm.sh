#!/usr/bin/env bash
# U4 on the Azure VM (Ubuntu 24.04, 2 vCPU Xeon Platinum 8370C).  Everything lives in ~/u4_vjcs_bench.
#
#   ./u4_vm.sh info            machine facts (CPU flags, kernel, JDK, rustc, gcc, go, memory, schedstat)
#   ./u4_vm.sh setup           unpack stores / e6, build the Rust verifier (nice 19)
#   ./u4_vm.sh scenario_a      bit-for-bit check against the Windows record (correctness only; nice 19)
#   ./u4_vm.sh pir_build       copy SimplePIR, build pirbench with cgo (gcc -O3 -march=native), upstream tests (nice 19)
#   ./u4_vm.sh smoke_b SECS    TLS server on 8443 with three small stores for SECS seconds (connectivity check)
#   ./u4_vm.sh smoke_c         one short live-epoch run (Java on Linux, e6 data)
#   --- clean-lab phases (Docker of /opt/tutorhub stopped by the orchestrator) ---
#   ./u4_vm.sh bench           verifier speed on the shared frames (Java 21, Rust)            -> out/bench_frames_linux.jsonl
#   ./u4_vm.sh scenario_c      readers 1..32, live epochs, Balana rwlock + atomic swap        -> out/scenario_c.jsonl
#   ./u4_vm.sh e9              SimplePIR with the C kernels, GOMAXPROCS=2 and 1                -> out/e9_*.json
#   ./u4_vm.sh server_b SECS   the U3Net TLS 1.3 server, all 26 stores, port 8443 (background; exits after SECS)
#   ./u4_vm.sh stop_b          stop the server
#   ./u4_vm.sh port8443        print listeners on 8443 (empty when closed)
set -u
cd "$(dirname "$0")" || exit 1
MODE="${1:-info}"
JAVA="${JAVA:-java}"
PORT="${PORT:-8443}"
JX="${JX:--Xms1g -Xmx1536m}"
mkdir -p out logs tls

say() { printf '%s\n' "$*"; }

# ---- one sample per second: /proc/stat (steal included), procs_running, MemAvailable, SwapFree, load1
SYSMON=""
sysmon_start() {
  local f="logs/sysmon_$1.csv"
  echo "epoch_s,user,nice,system,idle,iowait,irq,softirq,steal,procs_running,procs_blocked,mem_available_kb,swap_free_kb,load1" > "$f"
  (
    while :; do
      read -r _ u n s i w q sq st _ < /proc/stat 2>/dev/null
      pr=$(awk '/^procs_running/ {print $2}' /proc/stat 2>/dev/null)
      pb=$(awk '/^procs_blocked/ {print $2}' /proc/stat 2>/dev/null)
      ma=$(awk '/^MemAvailable:/ {print $2; exit}' /proc/meminfo 2>/dev/null)
      sf=$(awk '/^SwapFree:/ {print $2; exit}' /proc/meminfo 2>/dev/null)
      l1=$(cut -d' ' -f1 /proc/loadavg 2>/dev/null)
      echo "$(date +%s.%N | cut -c1-14),${u:-0},${n:-0},${s:-0},${i:-0},${w:-0},${q:-0},${sq:-0},${st:-0},${pr:-0},${pb:-0},${ma:-0},${sf:-0},${l1:-0}" >> "$f"
      sleep 1
    done
  ) &
  SYSMON=$!
}

sysmon_stop() {
  [ -n "$SYSMON" ] && kill "$SYSMON" 2>/dev/null
  wait "$SYSMON" 2>/dev/null
  SYSMON=""
  local f="logs/sysmon_$1.csv"
  awk -F, 'NR==2 {for (k=2;k<=9;k++) a[k]=$k} NR>2 {for (k=2;k<=9;k++) b[k]=$k; m=$12; n++}
    END { if (n < 1) { print "sysmon: no samples"; exit }
      tot=0; for (k=2;k<=9;k++) tot+=b[k]-a[k]; if (tot <= 0) tot=1
      steal=100*(b[9]-a[9])/tot; busy=100*(tot-(b[5]-a[5])-(b[6]-a[6]))/tot
      printf "sysmon %s: samples=%d cpu_busy=%.1f%% steal=%.3f%% last_mem_available_kb=%s\n", FILENAME, n, busy, steal, m
      if (steal > 1.0) print "WARNING: steal time above 1%" }' "$f" | tee -a out/sysmon_summary.txt
}

# ---- per-thread scheduler statistics of one process: cpu_ns and run-queue wait_ns summed over its threads
sched_sample() {   # pid outfile
  local pid=$1 f=$2
  while kill -0 "$pid" 2>/dev/null; do
    awk -v t="$(date +%s.%N | cut -c1-14)" 'BEGIN{c=0;w=0;s=0;n=0} {c+=$1; w+=$2; s+=$3; n++} END{if (n>0) printf "%s,%d,%.0f,%.0f,%.0f\n", t, n, c, w, s}' \
      /proc/"$pid"/task/*/schedstat 2>/dev/null >> "$f"
    sleep 0.5
  done
}

case "$MODE" in
info)
  {
    echo "{"
    echo "\"uname\":\"$(uname -a)\","
    echo "\"cpu_model\":\"$(awk -F': ' '/model name/ {print $2; exit}' /proc/cpuinfo)\","
    echo "\"nproc\":$(nproc),"
    echo "\"cpu_mhz\":\"$(awk -F': ' '/cpu MHz/ {print $2; exit}' /proc/cpuinfo)\","
    echo "\"flags_avx\":\"$(grep -o -w 'avx[0-9a-z_]*\|fma\|sha_ni\|vaes\|vpclmulqdq\|gfni' /proc/cpuinfo | sort -u | tr '\n' ' ')\","
    echo "\"lscpu_caches\":\"$(lscpu | grep -i 'cache' | tr -s ' ' | tr '\n' ';')\","
    echo "\"threads_per_core\":\"$(lscpu | awk -F: '/Thread\(s\) per core/ {gsub(/ /,"",$2); print $2}')\","
    echo "\"java\":\"$($JAVA -version 2>&1 | head -1 | tr -d '"')\","
    echo "\"rustc\":\"$(rustc --version)\","
    echo "\"gcc\":\"$(gcc --version | head -1)\","
    echo "\"go\":\"$(go version)\","
    echo "\"mem_total_kb\":$(awk '/^MemTotal:/ {print $2}' /proc/meminfo),"
    echo "\"mem_available_kb\":$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo),"
    echo "\"swap_total_kb\":$(awk '/^SwapTotal:/ {print $2}' /proc/meminfo),"
    echo "\"steal_jiffies\":$(awk '/^cpu / {print $9}' /proc/stat),"
    echo "\"schedstat_available\":$( [ -r /proc/self/schedstat ] && echo true || echo false ),"
    echo "\"clocksource\":\"$(cat /sys/devices/system/clocksource/clocksource0/current_clocksource 2>/dev/null)\","
    echo "\"loadavg\":\"$(cat /proc/loadavg)\""
    echo "}"
  } > out/vm_info.json
  cat out/vm_info.json
  ;;
setup)
  [ -d stores ] || tar -xzf stores.tar.gz
  [ -d e6 ] || tar -xzf e6.tar.gz
  t0=$(date +%s.%N)
  nice -n 19 rustc -O --edition 2021 -o out/verifier src/rust/verifier.rs 2> logs/rustc.log
  rc=$?
  say "rustc -O rc=$rc in $(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN {printf "%.1f", b-a}') s, 0 crates"
  echo "{\"rustc_rc\":$rc,\"rustc_seconds\":$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN {printf "%.1f", b-a}')}" > out/setup.json
  ;;
scenario_a)
  ok=1
  t0=$(date +%s.%N)
  if sha256sum -c SHA256SUMS --quiet > logs/sha256sums.log 2>&1; then sums=1; say "bundle files: SHA256SUMS OK"; else sums=0; ok=0; say "FAIL: SHA256SUMS"; fi
  nice -n 19 "$JAVA" -Xmx1536m -cp u3.jar StandaloneVerifier stream streams/scenario_a.frames | tr -d '\r' > out/a_java.txt
  jsha=$(sha256sum out/a_java.txt | cut -d' ' -f1); jl=$(wc -l < out/a_java.txt)
  if cmp -s out/a_java.txt streams/scenario_a.expected; then jok=1; say "Java verifier: $jl verdict lines identical ($jsha)"; else jok=0; ok=0; say "FAIL: Java verdict lines differ"; fi
  nice -n 19 ./out/verifier stream streams/scenario_a.frames | tr -d '\r' > out/a_rust.txt
  rsha=$(sha256sum out/a_rust.txt | cut -d' ' -f1); rl=$(wc -l < out/a_rust.txt)
  if cmp -s out/a_rust.txt streams/scenario_a.expected; then rok=1; say "Rust verifier: $rl verdict lines identical ($rsha)"; else rok=0; ok=0; say "FAIL: Rust verdict lines differ"; fi
  acc=$(grep -c '^0 ' out/a_java.txt)
  n=0; bad=0; lines=0
  for d in stores/*/; do
    s=$(basename "$d")
    nice -n 19 "$JAVA" -Xmx1536m -cp u3.jar U3Prover prove-all "stores/$s" 100 S0 S1 S1D S2 B0 | tr -d '\r' > "out/provers_$s.txt"
    if cmp -s "out/provers_$s.txt" "stores/$s/provers_expected.txt"; then :; else bad=$((bad+1)); say "FAIL: certificates of the Java provers differ on $s"; fi
    lines=$((lines + $(wc -l < "out/provers_$s.txt")))
    n=$((n+1))
  done
  [ "$bad" = "0" ] && say "Java provers: certificates identical on $n stores (S0, S1, S1D, S2, B0), $lines lines" || ok=0
  sec=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN {printf "%.1f", b-a}')
  [ "$ok" = "1" ] && say "SCENARIO_A PASS ($sec s)" || say "SCENARIO_A FAIL"
  echo "{\"scenario\":\"A\",\"pass\":$ok,\"sha256sums_ok\":$sums,\"java_lines\":$jl,\"java_sha256\":\"$jsha\",\"java_identical\":$jok,\"rust_lines\":$rl,\"rust_sha256\":\"$rsha\",\"rust_identical\":$rok,\"java_first_field_zero\":$acc,\"stores\":$n,\"prover_lines\":$lines,\"prover_mismatches\":$bad,\"seconds\":$sec}" > out/scenario_a.json
  ;;
pir_build)
  P="$HOME/u4_vjcs_bench/pir_cgo"
  export GOPATH="$P/gopath" GOCACHE="$P/gocache" GOMODCACHE="$P/gopath/pkg/mod" GOTMPDIR="$P/tmp" GOFLAGS= GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local GOTELEMETRY=off CGO_ENABLED=1
  mkdir -p "$GOPATH" "$GOCACHE" "$GOTMPDIR"
  cd "$P/pirbench" || exit 1
  t0=$(date +%s.%N)
  nice -n 19 go build -o "$P/pirbench_cgo" . > "$P/build_log.txt" 2>&1; brc=$?
  bsec=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN {printf "%.1f", b-a}')
  say "go build (cgo) rc=$brc in $bsec s"
  cd "$P/simplepir" || exit 1
  t0=$(date +%s.%N)
  nice -n 19 go test -count=1 -timeout 60m -run 'TestDB|TestSimplePir' -v ./pir/ > "$P/upstream_tests_cgo_log.txt" 2>&1; trc=$?
  tsec=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN {printf "%.1f", b-a}')
  np=$(grep -c '^--- PASS' "$P/upstream_tests_cgo_log.txt"); nf=$(grep -c '^--- FAIL' "$P/upstream_tests_cgo_log.txt")
  say "upstream tests (cgo) rc=$trc passed=$np failed=$nf in $tsec s"
  echo "{\"build_rc\":$brc,\"build_seconds\":$bsec,\"tests_rc\":$trc,\"tests_passed\":$np,\"tests_failed\":$nf,\"tests_seconds\":$tsec,\"gcc\":\"$(gcc --version | head -1)\",\"go\":\"$(go version)\",\"cflags\":\"$(grep -h 'cgo CFLAGS' "$P/simplepir/pir/"*.go | sort -u | tr '\n' ' ')\"}" > "$HOME/u4_vjcs_bench/bundle/out/pir_build.json"
  cat "$HOME/u4_vjcs_bench/bundle/out/pir_build.json"
  ;;
smoke_b)
  secs="${2:-60}"
  if [ ! -f tls/server.p12 ]; then
    keytool -genkeypair -alias u3 -keyalg EC -groupname secp256r1 -sigalg SHA256withECDSA -dname "CN=u3-store" -validity 3650 \
      -storetype PKCS12 -keystore tls/server.p12 -storepass changeit -keypass changeit >/dev/null 2>&1 || { say "FAIL: keytool"; exit 1; }
  fi
  pin=$("$JAVA" -cp u3.jar U3Net pin tls/server.p12 | tr -d '\r'); echo "$pin" > out/server_pin.txt
  nohup nice -n 10 "$JAVA" -Xms128m -Xmx512m -Du3.bind=0.0.0.0 "-Du3.exitAfterSeconds=$secs" -cp u3.jar U3Net server stores "$PORT" tls/server.p12 \
    kmarket-hier_k16 cedar_photoapp_k16 iam_identity_3_policies_k16 > logs/smoke_b_server.log 2>&1 &
  echo $! > out/smoke_b.pid
  for _ in $(seq 1 40); do grep -q READY logs/smoke_b_server.log && break; sleep 0.25; done
  say "PIN $pin"; head -1 logs/smoke_b_server.log
  ;;
smoke_c)
  nice -n 19 "$JAVA" -Xms256m -Xmx1g -cp u3.jar U3Live closed stores/xacml_itrust3_40_k16 e6/epochs.bin 1 1000 3 | tr -d '\r' | grep '^{' | head -c 600; echo
  ;;
bench)
  sysmon_start a
  ./bench_frames.sh out/bench_frames_linux.jsonl 30 15
  sysmon_stop a
  ;;
scenario_c)
  : > out/scenario_c.jsonl
  : > out/scenario_c_runs.csv
  echo "system,period_ms,readers,seconds,start_s,end_s,sched_file" > out/scenario_c_runs.csv
  sysmon_start c
  run_one() {   # system period readers seconds
    local sys=$1 per=$2 r=$3 secs=$4 tag="${1}_${2}_${3}"
    local sf="logs/sched_c_${tag}.csv"
    echo "t,threads,cpu_ns,wait_ns,slices" > "$sf"
    local t0; t0=$(date +%s.%N | cut -c1-14)
    if [ "$sys" = "cert-hier" ]; then
      "$JAVA" $JX "-Xlog:gc*:file=logs/gc_c_${tag}.log:time,uptime" -cp u3.jar U3Live closed stores/xacml_itrust3_40_k16 e6/epochs.bin "$r" "$per" "$secs" \
        > "logs/c_${tag}.out" 2> "logs/c_${tag}.err" &
    else
      local how=rwlock; [ "$sys" = "balana-swap" ] && how=swap
      "$JAVA" $JX -Dfile.encoding=UTF-8 "-Xlog:gc*:file=logs/gc_c_${tag}.log:time,uptime" -cp "engines/balana/*:u3_balana.jar" U3Balana closed e6/policy_base.xml e6/requests.txt e6/edits.txt \
        "out/scratch_policy_${sys}.xml" "$how" "$r" "$per" "$secs" > "logs/c_${tag}.out" 2> "logs/c_${tag}.err" &
    fi
    local pid=$!
    sched_sample "$pid" "$sf" &
    local sp=$!
    wait "$pid"; local rc=$?
    wait "$sp" 2>/dev/null
    local t1; t1=$(date +%s.%N | cut -c1-14)
    tr -d '\r' < "logs/c_${tag}.out" | grep '^{' | sed "s/^{/{\"u4_tag\":\"${tag}\",\"rc\":${rc},\"start_s\":${t0},\"end_s\":${t1},/" >> out/scenario_c.jsonl
    echo "$sys,$per,$r,$secs,$t0,$t1,$sf" >> out/scenario_c_runs.csv
    say "C $tag rc=$rc $(tr -d '\r' < "logs/c_${tag}.out" | grep -o '"throughput_per_s":[0-9.]*' | head -1)"
  }
  S1="${C_SECONDS_1S:-10}" S10="${C_SECONDS_10S:-21}" S60="${C_SECONDS_60S:-62}"
  for r in 1 2 4 8 16 32; do for sys in cert-hier balana-rwlock balana-swap; do run_one "$sys" 1000 "$r" "$S1"; done; done
  for r in 1 2 8 32; do for sys in cert-hier balana-rwlock balana-swap; do run_one "$sys" 10000 "$r" "$S10"; done; done
  for sys in cert-hier balana-rwlock; do run_one "$sys" 60000 2 "$S60"; done
  sysmon_stop c
  say "SCENARIO_C DONE $(wc -l < out/scenario_c.jsonl) runs"
  ;;
e9)
  P="$HOME/u4_vjcs_bench/pir_cgo"
  export GOMAXPROCS_SAVED="${GOMAXPROCS:-}"
  unset GOMAXPROCS
  sysmon_start e9
  mem() { awk '/^MemAvailable:/ {print $2}' /proc/meminfo; }
  rss_watch() {   # pid outfile
    while kill -0 "$1" 2>/dev/null; do
      awk -v t="$(date +%s)" '/^VmRSS:|^VmHWM:|^VmSwap:/ {v[$1]=$2} END {printf "%s,%s,%s,%s\n", t, v["VmRSS:"], v["VmHWM:"], v["VmSwap:"]}' /proc/"$1"/status 2>/dev/null >> "$2"
      sleep 1
    done
  }
  pb() {   # tag input procs mem-before extra-args...
    local tag=$1 inp=$2 procs=$3 membefore=$4; shift 4
    echo "t,vmrss_kb,vmhwm_kb,vmswap_kb" > "logs/rss_e9_${tag}.csv"
    local t0; t0=$(date +%s.%N | cut -c1-14)
    if [ "$procs" = "0" ]; then
      GOMEMLIMIT=3300MiB "$BIN" -in "$inp" -out "out/e9_${tag}.json" -reps 7 -max_elems 7e8 -full_setup_limit 2e10 "$@" > "logs/e9_${tag}.log" 2>&1 &
    else
      GOMAXPROCS=$procs GOMEMLIMIT=3300MiB "$BIN" -in "$inp" -out "out/e9_${tag}.json" -reps 7 -max_elems 7e8 -full_setup_limit 2e10 "$@" > "logs/e9_${tag}.log" 2>&1 &
    fi
    local pid=$!
    rss_watch "$pid" "logs/rss_e9_${tag}.csv" &
    local wp=$!
    wait "$pid"; local rc=$?
    wait "$wp" 2>/dev/null
    local t1; t1=$(date +%s.%N | cut -c1-14)
    echo "{\"tag\":\"$tag\",\"rc\":$rc,\"start_s\":$t0,\"end_s\":$t1,\"mem_available_kb_before\":$membefore,\"procs\":$procs,\"input\":\"$inp\"}" >> out/e9_runs.jsonl
    say "E9 $tag rc=$rc $(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.1f", b-a}') s"
  }
  : > out/e9_runs.jsonl
  BIN="$P/pirbench_cgo"
  need=3150000      # kB: iam_corpus_1729 at k = 2 peaks near 3.35 GB (2.34 GB matrix + 0.78 GB squished copy); 2 GiB swap absorbs the rest
  guarded() {   # tag input procs extra...
    local m; m=$(mem)
    if [ "$m" -ge "$need" ]; then pb "$1" "$2" "$3" "$m" "${@:4}"
    else echo "{\"tag\":\"$1\",\"skipped\":\"memory guard: MemAvailable ${m} kB < ${need} kB\"}" >> out/e9_runs.jsonl; say "E9 $1 skipped: MemAvailable $m kB"; fi
  }
  m=$(mem); pb default_main "$P/in_default_main.json" 0 "$m"
  m=$(mem); pb default_corpus16 "$P/in_default_corpus16.json" 0 "$m"
  guarded default_corpus2 "$P/in_default_corpus2.json" 0
  m=$(mem); pb g1_main "$P/in_g1_main.json" 1 "$m" -online_only
  guarded g1_corpus2 "$P/in_g1_corpus2.json" 1 -online_only
  # the pure-Go kernels of U3 (CGO_ENABLED=0) on the same Xeon: separates "C kernel vs Go" from "Xeon vs i5"
  BIN="$P/pirbench_purego_bin"
  m=$(mem); pb purego_hint "$P/in_purego_hint.json" 0 "$m"
  m=$(mem); pb purego_g1 "$P/in_purego_g1.json" 1 "$m" -online_only
  # the same C kernels built with CGO_CFLAGS=-mprefer-vector-width=512 (gcc keeps 256-bit vectors on this CPU otherwise)
  BIN="$P/pirbench_cgo512"
  m=$(mem); pb avx512_hint "$P/in_purego_hint.json" 0 "$m"
  m=$(mem); pb avx512_g1 "$P/in_purego_g1.json" 1 "$m" -online_only
  BIN="$P/pirbench_cgo"
  sysmon_stop e9
  say "E9 DONE"
  ;;
server_b)
  secs="${2:-1500}"
  if [ ! -f tls/server.p12 ]; then
    keytool -genkeypair -alias u3 -keyalg EC -groupname secp256r1 -sigalg SHA256withECDSA -dname "CN=u3-store" -validity 3650 \
      -storetype PKCS12 -keystore tls/server.p12 -storepass changeit -keypass changeit >/dev/null 2>&1 || { say "FAIL: keytool"; exit 1; }
  fi
  pin=$("$JAVA" -cp u3.jar U3Net pin tls/server.p12 | tr -d '\r'); echo "$pin" > out/server_pin.txt
  names=""; for d in stores/*/; do names="$names $(basename "$d")"; done
  nohup ./u4_vm.sh sysmon b > /dev/null 2>&1 &
  echo $! > out/sysmon_b.pid
  # shellcheck disable=SC2086
  nohup "$JAVA" -Xms1g -Xmx2400m "-Xlog:gc*:file=logs/gc_b.log:time,uptime" -Du3.bind=0.0.0.0 "-Du3.exitAfterSeconds=$secs" \
    -cp u3.jar U3Net server stores "$PORT" tls/server.p12 $names > logs/server_b.log 2>&1 &
  echo $! > out/server_b.pid
  for _ in $(seq 1 120); do grep -q READY logs/server_b.log && break; sleep 0.25; done
  say "PIN $pin"; head -1 logs/server_b.log
  ;;
sysmon)
  sysmon_start "$2"
  trap 'kill $SYSMON 2>/dev/null; exit 0' TERM INT
  wait "$SYSMON"
  ;;
stop_b)
  [ -f out/server_b.pid ] && kill "$(cat out/server_b.pid)" 2>/dev/null
  [ -f out/sysmon_b.pid ] && kill "$(cat out/sysmon_b.pid)" 2>/dev/null
  sleep 1.5
  awk -F, 'NR==2 {for (k=2;k<=9;k++) a[k]=$k} NR>2 {for (k=2;k<=9;k++) b[k]=$k; n++}
    END { if (n < 1) { print "sysmon b: no samples"; exit } tot=0; for (k=2;k<=9;k++) tot+=b[k]-a[k]; if (tot<=0) tot=1
      printf "sysmon logs/sysmon_b.csv: samples=%d cpu_busy=%.1f%% steal=%.3f%%\n", n, 100*(tot-(b[5]-a[5])-(b[6]-a[6]))/tot, 100*(b[9]-a[9])/tot }' logs/sysmon_b.csv | tee -a out/sysmon_summary.txt
  ;;
port8443)
  ss -tlnp 2>/dev/null | grep ":$PORT " || true
  ;;
*)
  say "usage: $0 info|setup|scenario_a|pir_build|smoke_b|smoke_c|bench|scenario_c|e9|server_b|stop_b|port8443"; exit 2 ;;
esac
