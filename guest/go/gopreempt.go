// A goroutine that spins without ever calling a function. The Go runtime
// gets the processor back from it with a signal; without signals the main
// goroutine would never run again.
package main

import (
	"fmt"
	"time"
)

func main() {
	go func() {
		for {
		}
	}()
	time.Sleep(50 * time.Millisecond)
	fmt.Println("the main goroutine ran again while another one spins")
}
