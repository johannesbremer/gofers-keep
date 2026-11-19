// The arguments and the environment a program is started with.
package main

import (
	"fmt"
	"os"
)

func main() {
	fmt.Println(len(os.Args)-1, "arguments:", os.Args[1:])
	fmt.Println("GREETING is", os.Getenv("GREETING"))
}
