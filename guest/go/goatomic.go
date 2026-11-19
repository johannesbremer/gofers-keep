// Atomic updates under contention: counters that many goroutines add to
// and swap, with and without locks. Every lost update would show in the
// sums.
package main

import (
	"fmt"
	"sync"
	"sync/atomic"
)

func main() {
	var added, swapped atomic.Int64
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 20000; i++ {
				added.Add(1)
				for {
					old := swapped.Load()
					if swapped.CompareAndSwap(old, old+3) {
						break
					}
				}
			}
		}()
	}
	wg.Wait()
	fmt.Println("added:", added.Load(), "swapped:", swapped.Load())
}
