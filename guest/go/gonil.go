// A nil pointer in Go: the runtime turns the fault into a panic, and the
// program recovers from it.
package main

import (
	"fmt"
	"os"
)

type point struct{ x, y int }

func read(p *point) (y int, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("recovered: %v", r)
		}
	}()
	return p.y, nil
}

func main() {
	fmt.Println(read(&point{1, 2}))
	fmt.Println(read(nil))
	// And once more, to see that the first fault left everything in order.
	fmt.Println(read(nil))
	var m map[string]int
	defer func() {
		fmt.Println("at the end:", recover())
		os.Exit(0)
	}()
	m["x"] = 1
}
