//go:build !windows

package main

import "time"

const clockName = "Go monotonic clock (clock_gettime)"

var epoch = time.Now()

func now() int64 { return int64(time.Since(epoch)) }

func since(t int64) time.Duration { return time.Duration(now() - t) }

// pinFastest: no pinning outside Windows (the cloud VM has identical virtual CPUs).
func pinFastest(ncpu int) (int, []float64) { return -1, nil }
