// Primes below 50 million in a byte array.
package main

import "fmt"

func countPrimes(n int) int {
	composite := make([]bool, n)
	count := 0
	for i := 2; i < n; i++ {
		if !composite[i] {
			count++
			for j := i * i; j < n; j += i {
				composite[j] = true
			}
		}
	}
	return count
}

func main() { fmt.Println(countPrimes(50000000)) }
