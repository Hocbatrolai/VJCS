//go:build windows

package main

import (
	"syscall"
	"time"
	"unsafe"
)

// On Windows the Go runtime clock ticks with the system timer (0.5 - 15.6 ms), too coarse
// for operations of a few microseconds; QueryPerformanceCounter is used instead.
var (
	k32     = syscall.NewLazyDLL("kernel32.dll")
	qpc     = k32.NewProc("QueryPerformanceCounter")
	qpf     = k32.NewProc("QueryPerformanceFrequency")
	qpcFreq int64
)

func init() {
	qpf.Call(uintptr(unsafe.Pointer(&qpcFreq)))
}

const clockName = "QueryPerformanceCounter"

func now() int64 {
	var c int64
	qpc.Call(uintptr(unsafe.Pointer(&c)))
	return c
}

func since(t int64) time.Duration {
	return time.Duration(float64(now()-t) / float64(qpcFreq) * 1e9)
}

var (
	setAffinity = k32.NewProc("SetThreadAffinityMask")
	curThread   = k32.NewProc("GetCurrentThread")
	switchTo    = k32.NewProc("SwitchToThread")
)

// pinFastest binds the calling OS thread (the caller holds runtime.LockOSThread) to the
// logical CPU on which a fixed integer loop runs fastest.  On a hybrid processor
// (performance and efficiency cores) the single measuring thread otherwise lands on either
// kind, which shows as a twofold spread in the timings.  Returns the CPU and the
// calibration time of every CPU in microseconds.
func pinFastest(ncpu int) (int, []float64) {
	h, _, _ := curThread.Call()
	if ncpu > 64 {
		ncpu = 64
	}
	cal := make([]float64, ncpu)
	best := -1
	for cpu := 0; cpu < ncpu; cpu++ {
		if r, _, _ := setAffinity.Call(h, uintptr(1)<<uint(cpu)); r == 0 {
			cal[cpu] = -1
			continue
		}
		switchTo.Call()
		m := 1e18
		for rep := 0; rep < 5; rep++ {
			t := now()
			spin()
			if d := float64(since(t).Nanoseconds()) / 1e3; d < m {
				m = d
			}
		}
		cal[cpu] = m
		if best < 0 || m < cal[best] {
			best = cpu
		}
	}
	if best >= 0 {
		setAffinity.Call(h, uintptr(1)<<uint(best))
		switchTo.Call()
	}
	return best, cal
}
