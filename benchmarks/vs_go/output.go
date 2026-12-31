// Prints a million lines with ints and floats through a buffered writer.
package main

import (
	"bufio"
	"os"
	"strconv"
)

func main() {
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	x := 0.5
	for i := range 1000000 {
		out.WriteString(strconv.Itoa(i))
		out.WriteString(" ")
		out.WriteString(strconv.FormatFloat(x, 'f', -1, 64))
		out.WriteString("\n")
		x = float64(x*1.0000123) + 0.1 // no fused multiply-add, which would round once
	}
}
