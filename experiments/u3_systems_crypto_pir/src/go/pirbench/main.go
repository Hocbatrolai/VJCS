// pirbench: calibration of SimplePIR (Henzinger et al., USENIX Security 2023) on the page
// stores of the paper, with the authors' code (package pir, a read-only copy under
// work/simplepir_bench).  One database record is one index page padded to the largest page
// (B_max bytes), so a query for a page hides which page is read (Profile P).
//
// For every shape (N records of recBytes bytes) the program follows the calls of the
// library's own RunPIR:   PickParams -> SetupDB -> Init -> Setup -> Query -> Answer -> Recover
// and checks, for a few records,
//   (1) the library check:  Recover(...) == Database.GetElem(i)   (GetElem read before Setup);
//   (2) every recovered Z_p digit of the record equals the digit stored in the database;
//   (3) the record was planted from recBytes known bytes; the bytes decoded from the
//       recovered digits are identical (SHA-256).
// Large databases: the hint H = DB*A is computed by the library's MatrixMul on row blocks in
// parallel goroutines (H is a row-wise product, so the blocks are the rows of the same H);
// its single-thread cost is measured on one block and extrapolated, and reported as such.
//
// Usage: pirbench -in shapes.json -out result.json [-reps 7] [-online_only] [-full_setup_limit 2e10]
package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/big"
	"os"
	"runtime"
	"runtime/debug"
	"sort"
	"sync"
	"time"

	"github.com/ahenzinger/simplepir/pir"
)

const (
	logQ     = uint64(32)
	secParam = uint64(1 << 10)
)

type Shape struct {
	ID       string `json:"id"`
	Store    string `json:"store"`
	K        string `json:"k"`
	NPages   uint64 `json:"n_pages"`
	BMax     uint64 `json:"b_max"`
	C        int    `json:"c"`
	Chunks   uint64 `json:"chunks"` // records per page (1: a record is a whole page)
}

type Stat struct {
	Median float64 `json:"median"`
	Min    float64 `json:"min"`
	Max    float64 `json:"max"`
	N      int     `json:"n"`
}

func stat(xs []float64) Stat {
	if len(xs) == 0 {
		return Stat{}
	}
	s := append([]float64(nil), xs...)
	sort.Float64s(s)
	med := s[len(s)/2]
	if len(s)%2 == 0 {
		med = (s[len(s)/2-1] + s[len(s)/2]) / 2
	}
	return Stat{med, s[0], s[len(s)-1], len(s)}
}

type splitmix struct{ x uint64 }

func (s *splitmix) next() uint64 {
	s.x += 0x9E3779B97F4A7C15
	z := s.x
	z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
	z = (z ^ (z >> 27)) * 0x94D049BB133111EB
	return z ^ (z >> 31)
}

// recordBytes: the known content planted in record idx (a SHA-256 counter stream).
func recordBytes(seed string, idx uint64, n uint64) []byte {
	out := make([]byte, 0, n+32)
	var ctr [16]byte
	binary.BigEndian.PutUint64(ctr[:8], idx)
	for c := uint64(0); uint64(len(out)) < n; c++ {
		binary.BigEndian.PutUint64(ctr[8:], c)
		h := sha256.Sum256(append([]byte(seed), ctr[:]...))
		out = append(out, h[:]...)
	}
	return out[:n]
}

// digitsOf: base-p digits (least significant first) of the big-endian integer in b; exactly ne digits.
func digitsOf(b []byte, p uint64, ne uint64) []uint64 {
	// peel six digits at a time: p^6 < 2^63 for every p of the parameter table (p < 1024)
	chunk, k := uint64(1), 0
	for chunk <= math.MaxUint64/p/2 && k < 6 {
		chunk *= p
		k++
	}
	x := new(big.Int).SetBytes(b)
	div := new(big.Int).SetUint64(chunk)
	rem := new(big.Int)
	out := make([]uint64, 0, ne+uint64(k))
	for uint64(len(out)) < ne {
		x.QuoRem(x, div, rem)
		r := rem.Uint64()
		for j := 0; j < k; j++ {
			out = append(out, r%p)
			r /= p
		}
	}
	for _, v := range out[ne:] {
		if v != 0 {
			panic("record does not fit Ne digits")
		}
	}
	if x.Sign() != 0 {
		panic("record does not fit Ne digits")
	}
	return out[:ne]
}

func bytesOf(d []uint64, p uint64, n uint64) []byte {
	x := new(big.Int)
	bp := new(big.Int).SetUint64(p)
	t := new(big.Int)
	for i := len(d) - 1; i >= 0; i-- {
		x.Mul(x, bp)
		x.Add(x, t.SetUint64(d[i]))
	}
	out := make([]byte, n)
	x.FillBytes(out)
	return out
}

// recoverDigits repeats the arithmetic of SimplePIR.Recover and returns every digit of the
// record (Recover folds them into one uint64, which cannot hold a long record).
func recoverDigits(i uint64, offline pir.Msg, query pir.Msg, answer pir.Msg, client pir.State, p pir.Params, info pir.DBinfo) []uint64 {
	secret := client.Data[0]
	H := offline.Data[0]
	ans := answer.Data[0]
	ratio := p.P / 2
	offset := uint64(0)
	for j := uint64(0); j < p.M; j++ {
		offset += ratio * query.Data[0].Get(j, 0)
	}
	offset %= (1 << p.Logq)
	offset = (1 << p.Logq) - offset
	row := i / p.M
	interm := pir.MatrixMul(H, secret)
	q := uint64(1) << info.Logq
	out := make([]uint64, 0, info.Ne)
	for j := row * info.Ne; j < (row+1)*info.Ne; j++ {
		noised := uint64(uint32(ans.Get(j, 0)-interm.Get(j, 0))) + offset
		v := p.Round(noised)
		v = (v + info.P/2) % q
		out = append(out, v%info.P)
	}
	return out
}

type Result struct {
	ID       string                 `json:"id"`
	Store    string                 `json:"store"`
	K        string                 `json:"k"`
	Chunks   uint64                 `json:"chunks"`
	Status   string                 `json:"status"`
	Records  uint64                 `json:"records"`
	RecBytes uint64                 `json:"record_bytes"`
	C        int                    `json:"c"`
	Params   map[string]interface{} `json:"params"`
	Sizes    map[string]interface{} `json:"sizes"`
	Memory   map[string]interface{} `json:"memory"`
	Times    map[string]interface{} `json:"times"`
	Rate     map[string]interface{} `json:"rate"`
	Request  map[string]interface{} `json:"request_with_c_queries"`
	Check    map[string]interface{} `json:"correctness"`
}

func ms(d time.Duration) float64 { return float64(d.Nanoseconds()) / 1e6 }

var spinBuf [4096]uint32

// spin: a fixed piece of 32-bit multiply-add work (about a third of a millisecond), used to compare CPUs.
func spin() uint32 {
	var acc uint32
	for r := 0; r < 64; r++ {
		for i := range spinBuf {
			spinBuf[i] += uint32(i)*2654435761 + acc
			acc += spinBuf[i] * 31
		}
	}
	return acc
}

// sample: reps timings of f in milliseconds.  An operation shorter than 2 ms is repeated
// inside each timing (the mean of the inner repetitions is one sample), so that the clock
// resolution does not show; its first, cold call is not kept.
func sample(reps int, f func()) []float64 {
	t0 := now()
	f()
	one := since(t0)
	out := make([]float64, 0, reps)
	iters := 1
	if one < 2*time.Millisecond {
		d := one
		if d < time.Microsecond {
			d = time.Microsecond
		}
		iters = int(2*time.Millisecond/d) + 1
		if iters > 5000 {
			iters = 5000
		}
	} else {
		out = append(out, ms(one))
	}
	for len(out) < reps {
		runtime.GC()
		t0 = now()
		for k := 0; k < iters; k++ {
			f()
		}
		out = append(out, ms(since(t0))/float64(iters))
	}
	return out
}

func run(sh Shape, reps int, onlineOnly bool, fullLimit float64, maxElems float64) (res Result) {
	res = Result{ID: sh.ID, Store: sh.Store, K: sh.K, Chunks: sh.Chunks, C: sh.C}
	chunks := sh.Chunks
	if chunks == 0 {
		chunks = 1
	}
	N := sh.NPages * chunks
	recBytes := (sh.BMax + chunks - 1) / chunks
	d := recBytes * 8
	res.Records, res.RecBytes = N, recBytes
	pi := pir.SimplePIR{}
	p := pi.PickParams(N, d, secParam, logQ)
	T := float64(p.L) * float64(p.M)
	res.Params = map[string]interface{}{"lwe_n": p.N, "logq": p.Logq, "p": p.P, "sigma": p.Sigma, "L": p.L, "M": p.M,
		"log2_p": math.Log2(float64(p.P)), "delta": p.Delta()}
	if T > maxElems {
		res.Status = "skipped: database matrix above the memory limit of this run"
		return
	}
	DB := pir.SetupDB(N, d, &p)
	info := DB.Info
	res.Params["Ne_zp_elements_per_record"] = info.Ne
	res.Params["records_per_column"] = p.L / info.Ne
	res.Params["squishing"] = 3
	if info.Packing != 0 {
		res.Status = "skipped: record shorter than one Z_p element"
		return
	}
	// ---- database: random Z_p digits (as MakeRandomDB), three records planted from known bytes
	t0 := now()
	DB.Data = pir.MatrixNew(p.L, p.M)
	rng := splitmix{x: 0x5EED0000 + N*31 + d}
	for i := uint64(0); i < p.L; i++ {
		for j := uint64(0); j < p.M; j++ {
			DB.Data.Set(rng.next()%p.P, i, j)
		}
	}
	samples := []uint64{0, N / 2, N - 1}
	if N < 3 {
		samples = samples[:1]
	}
	planted := map[uint64][]uint64{}
	plantedSHA := map[uint64][32]byte{}
	for _, idx := range samples {
		b := recordBytes("u3-pir-"+sh.ID, idx, recBytes)
		dg := digitsOf(b, p.P, info.Ne)
		for j, v := range dg {
			DB.Data.Set(v, (idx/p.M)*info.Ne+uint64(j), idx%p.M)
		}
		planted[idx] = dg
		plantedSHA[idx] = sha256.Sum256(b)
	}
	DB.Data.Sub(p.P / 2) // map digits to [-p/2, p/2), as MakeRandomDB / MakeDB do
	want := map[uint64]uint64{}
	for _, idx := range samples {
		want[idx] = DB.GetElem(idx)
	}
	fill := since(t0)
	res.Memory = map[string]interface{}{
		"db_matrix_elements":             T,
		"db_matrix_bytes_one_word_each":  T * 4,
		"db_matrix_bytes_squished":       float64(p.L) * float64((p.M+2)/3) * 4,
		"padded_store_bytes":             float64(N) * float64(recBytes),
		"plaintext_bits_per_32bit_word":  3 * math.Log2(float64(p.P)),
	}
	// ---- shared matrix A (client and server expand it from a 16-byte seed)
	t0 = now()
	shared := pi.Init(info, p)
	initT := since(t0)
	A := shared.Data[0]
	res.Times = map[string]interface{}{"fill_db_s": fill.Seconds(), "init_A_s": initT.Seconds()}
	res.Sizes = map[string]interface{}{
		"hint_bytes":             p.L * p.N * p.Logq / 8,
		"seed_bytes_for_A":       16,
		"A_matrix_bytes_if_sent": p.M * p.N * p.Logq / 8,
		"answer_bytes_per_query": p.L * p.Logq / 8,
	}
	// ---- offline phase: the hint
	var server pir.State
	var offline pir.Msg
	multAdds := T * float64(p.N)
	res.Times["hint_mult_adds"] = multAdds
	if onlineOnly {
		DB.Data.Add(p.P / 2)
		DB.Squish()
		server = pir.MakeState()
		res.Times["hint"] = "not computed (online-only pass)"
	} else if multAdds <= fullLimit {
		t0 = now()
		server, offline = pi.Setup(DB, shared, p)
		st := since(t0)
		res.Times["hint"] = map[string]interface{}{"path": "library Setup, one thread", "seconds_measured": st.Seconds(),
			"mult_adds_per_s": multAdds / st.Seconds()}
	} else {
		// single-thread rate on one block of rows, then all rows in parallel
		blk := uint64(math.Ceil(2.0e9 / (float64(p.M) * float64(p.N))))
		if blk < 1 {
			blk = 1
		}
		if blk > p.L {
			blk = p.L
		}
		t0 = now()
		_ = pir.MatrixMul(DB.Data.SelectRows(0, blk), A)
		one := since(t0)
		rate := float64(blk) * float64(p.M) * float64(p.N) / one.Seconds()
		workers := runtime.GOMAXPROCS(0)
		per := (p.L + uint64(workers) - 1) / uint64(workers)
		parts := make([]*pir.Matrix, workers)
		var wg sync.WaitGroup
		t0 = now()
		for w := 0; w < workers; w++ {
			off := uint64(w) * per
			if off >= p.L {
				break
			}
			nb := per
			if off+nb > p.L {
				nb = p.L - off
			}
			wg.Add(1)
			go func(w int, off, nb uint64) {
				defer wg.Done()
				parts[w] = pir.MatrixMul(DB.Data.SelectRows(off, nb), A)
			}(w, off, nb)
		}
		wg.Wait()
		wall := since(t0)
		H := pir.MatrixZeros(0, 0)
		for _, m := range parts {
			if m != nil {
				H.Concat(m)
			}
		}
		if H.Rows != p.L || H.Cols != p.N {
			panic("hint dimensions")
		}
		DB.Data.Add(p.P / 2)
		DB.Squish()
		server, offline = pir.MakeState(), pir.MakeMsg(H)
		res.Times["hint"] = map[string]interface{}{"path": "library MatrixMul on row blocks, parallel goroutines",
			"workers": workers, "wall_seconds_measured": wall.Seconds(),
			"single_thread_block_rows": blk, "single_thread_block_seconds_measured": one.Seconds(),
			"mult_adds_per_s": rate, "seconds_one_thread_extrapolated": multAdds / rate}
	}
	info = DB.Info // Squish() recorded the packing (basis 10, three digits per word)
	runtime.GC()
	debug.FreeOSMemory()
	// ---- online phase
	var qT, aT, rT []float64
	check := map[string]interface{}{"records_checked": len(samples)}
	okLib, okDigits, okBytes := 0, 0, 0
	var lastQ pir.Msg
	for si, idx := range samples {
		nrep := reps
		if si > 0 {
			nrep = (reps + 1) / 2
		}
		var client pir.State
		var q, ans pir.Msg
		qT = append(qT, sample(nrep, func() { client, q = pi.Query(idx, shared, p, info) })...)
		lastQ = q
		aT = append(aT, sample(nrep, func() { ans = pi.Answer(DB, pir.MakeMsgSlice(q), server, shared, p) })...)
		if onlineOnly {
			continue
		}
		var got uint64
		rT = append(rT, sample(nrep, func() { got = pi.Recover(idx, 0, offline, q, ans, shared, client, p, info) })...)
		if got == want[idx] {
			okLib++
		}
		dg := recoverDigits(idx, offline, q, ans, client, p, info)
		same := len(dg) == len(planted[idx])
		for j := range dg {
			if !same || dg[j] != planted[idx][j] {
				same = false
				break
			}
		}
		if same {
			okDigits++
		}
		if sha256.Sum256(bytesOf(dg, p.P, recBytes)) == plantedSHA[idx] {
			okBytes++
		}
		runtime.GC()
	}
	res.Sizes["query_bytes_per_query"] = lastQ.Size() * p.Logq / 8
	res.Times["query_ms"] = stat(qT)
	res.Times["answer_ms"] = stat(aT)
	am := math.Max(stat(aT).Median, 1e-6) / 1e3
	res.Rate = map[string]interface{}{
		"answer_mib_per_s_library_formula": math.Log2(float64(p.P)) * T / (8 * 1024 * 1024 * am),
		"answer_padded_store_mib_per_s":    float64(N) * float64(recBytes) / (1024 * 1024 * am),
		"answer_mult_adds_per_s":           T / am,
	}
	if !onlineOnly {
		res.Times["recover_ms"] = stat(rT)
		check["library_recover_equals_getelem"] = okLib
		check["all_digits_equal"] = okDigits
		check["bytes_sha256_equal"] = okBytes
		check["ok"] = okLib == len(samples) && okDigits == len(samples) && okBytes == len(samples)
	}
	res.Check = check
	// ---- one request = c independent page queries (each a full pass over the database)
	c := sh.C * int(chunks)
	if c > 0 {
		var cq, ca, cr time.Duration
		good, rounds := 0, 0
		for start := now(); rounds == 0 || (since(start) < 20*time.Millisecond && rounds < 2000); rounds++ {
			for i := 0; i < c; i++ {
				idx := samples[i%len(samples)]
				t0 = now()
				client, q := pi.Query(idx, shared, p, info)
				cq += since(t0)
				t0 = now()
				ans := pi.Answer(DB, pir.MakeMsgSlice(q), server, shared, p)
				ca += since(t0)
				if !onlineOnly {
					t0 = now()
					got := pi.Recover(idx, 0, offline, q, ans, shared, client, p, info)
					cr += since(t0)
					if got == want[idx] {
						good++
					}
				}
			}
		}
		qb := lastQ.Size() * p.Logq / 8
		res.Request = map[string]interface{}{"queries": c, "upload_bytes": uint64(c) * qb,
			"download_bytes": uint64(c) * p.L * p.Logq / 8, "requests_timed": rounds,
			"client_query_ms_measured": ms(cq) / float64(rounds), "server_answer_ms_measured": ms(ca) / float64(rounds)}
		if !onlineOnly {
			res.Request["client_recover_ms_measured"] = ms(cr) / float64(rounds)
			res.Request["recovered_ok"] = good == c*rounds
		}
	}
	res.Status = "ok"
	return
}

func main() {
	in := flag.String("in", "", "shapes JSON")
	out := flag.String("out", "", "result JSON")
	reps := flag.Int("reps", 7, "repetitions of Query / Answer / Recover on the first record")
	onlineOnly := flag.Bool("online_only", false, "skip hint and Recover (FakeSetup path of the library benchmarks)")
	fullLimit := flag.Float64("full_setup_limit", 2e10, "largest L*M*n for the single-thread library Setup")
	maxElems := flag.Float64("max_elems", 7e8, "largest database matrix (Z_p elements)")
	noPin := flag.Bool("no_pin", false, "do not bind the measuring thread to the fastest CPU (Windows)")
	flag.Parse()
	runtime.LockOSThread()
	pinned, cal := -1, []float64(nil)
	if !*noPin {
		pinned, cal = pinFastest(runtime.NumCPU())
	}
	raw, err := os.ReadFile(*in)
	if err != nil {
		panic(err)
	}
	var shapes []Shape
	if err := json.Unmarshal(raw, &shapes); err != nil {
		panic(err)
	}
	doc := map[string]interface{}{
		"go":         runtime.Version(),
		"goos":       runtime.GOOS,
		"goarch":     runtime.GOARCH,
		"gomaxprocs": runtime.GOMAXPROCS(0),
		"num_cpu":    runtime.NumCPU(),
		"cgo_kernel": cgoKernel,
		"online_only": *onlineOnly,
		"reps":       *reps,
		"clock":      clockName,
		"measuring_thread_pinned_to_cpu": pinned,
		"cpu_calibration_us":             cal,
	}
	var results []Result
	for _, sh := range shapes {
		t0 := now()
		r := run(sh, *reps, *onlineOnly, *fullLimit, *maxElems)
		if r.Times == nil {
			r.Times = map[string]interface{}{}
		}
		r.Times["shape_total_s"] = since(t0).Seconds()
		results = append(results, r)
		fmt.Fprintf(os.Stderr, "[pirbench] %s %s %.1fs\n", sh.ID, r.Status, since(t0).Seconds())
		runtime.GC()
		debug.FreeOSMemory()
		doc["results"] = results
		b, err := json.MarshalIndent(doc, "", " ")
		if err != nil {
			panic(err)
		}
		if err := os.WriteFile(*out, b, 0o644); err != nil {
			panic(err)
		}
	}
}
