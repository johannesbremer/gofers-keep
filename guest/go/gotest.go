// The Go runtime at work: goroutines, channels, the garbage collector,
// maps, sorting, timers, floating point and formatted output.
package main

import (
	"fmt"
	"math"
	"sort"
	"strings"
	"sync"
	"time"
)

type node struct {
	next  *node
	value int
}

func main() {
	// Goroutines that talk over a channel.
	results := make(chan int)
	var wg sync.WaitGroup
	for i := 1; i <= 8; i++ {
		wg.Add(1)
		go func(n int) {
			defer wg.Done()
			sum := 0
			for k := 1; k <= n*1000; k++ {
				sum += k
			}
			results <- sum
		}(i)
	}
	go func() { wg.Wait(); close(results) }()
	var sums []int
	for s := range results {
		sums = append(sums, s)
	}
	sort.Ints(sums)
	fmt.Println("sums:", sums)

	// A mutex under contention.
	var mu sync.Mutex
	counter := 0
	var wg2 sync.WaitGroup
	for i := 0; i < 4; i++ {
		wg2.Add(1)
		go func() {
			defer wg2.Done()
			for k := 0; k < 10000; k++ {
				mu.Lock()
				counter++
				mu.Unlock()
			}
		}()
	}
	wg2.Wait()
	fmt.Println("counter:", counter)

	// Enough garbage for several collections.
	total := 0
	for round := 0; round < 50; round++ {
		var head *node
		for i := 0; i < 20000; i++ {
			head = &node{head, i}
		}
		for n := head; n != nil; n = n.next {
			total += n.value
		}
	}
	fmt.Println("garbage:", total)

	// A map and strings.
	words := strings.Fields("the quick brown fox jumps over the lazy dog the end")
	count := map[string]int{}
	for _, w := range words {
		count[w]++
	}
	keys := make([]string, 0, len(count))
	for k := range count {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	fmt.Println("words:", len(keys), "the:", count["the"], strings.ToUpper(keys[0]))

	// Floating point, formatted.
	fmt.Printf("floats: %.6f %.3e %g %v\n", math.Pi, math.Sqrt(2)*1e10, 1.0/3.0, math.Floor(-2.5))
	fmt.Printf("fma: %.17g\n", math.FMA(1e16+1, 1e16-1, -1e32))

	// A timer and a sleeping goroutine.
	start := time.Now()
	done := make(chan bool)
	go func() {
		time.Sleep(30 * time.Millisecond)
		done <- true
	}()
	select {
	case <-done:
		fmt.Println("timer: slept at least 30ms:", time.Since(start) >= 30*time.Millisecond)
	case <-time.After(5 * time.Second):
		fmt.Println("timer: timed out")
	}
}
