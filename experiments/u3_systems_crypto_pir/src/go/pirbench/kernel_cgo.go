//go:build cgo

package main

// the C kernels of pir.c (gcc -O3 -march=native) are linked in
const cgoKernel = true
