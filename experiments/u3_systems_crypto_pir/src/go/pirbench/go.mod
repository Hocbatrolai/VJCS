module u3/pirbench

go 1.18

require github.com/ahenzinger/simplepir v0.0.0

// The SimplePIR sources are a read-only copy made by run_u33_pir.py (pure-Go kernels when
// cgo is off, the untouched upstream tree with --cgo).
replace github.com/ahenzinger/simplepir => ../../../work/simplepir_bench/simplepir
