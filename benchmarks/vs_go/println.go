// Prints a million short lines in the simplest way of the language.
package main

import "fmt"

func main() {
	for i := range 1000000 {
		fmt.Println(i, "squared is", i*i)
	}
}
