// Hash map with string keys: counts words that repeat, then looks them up.
package main

import "fmt"

const WORDS = 200000

func main() {
	var words []string
	for i := range WORDS {
		words = append(words, fmt.Sprintf("word-%d", i*7919%1000003))
	}
	counts := make(map[string]int)
	at := 1
	for range 3000000 {
		at = (at * 48271) % 2147483647
		counts[words[at%WORDS]]++
	}
	sum := 0
	for range 5 {
		for _, w := range words {
			sum += counts[w]
		}
	}
	most := 0
	for _, n := range counts {
		most = max(most, n)
	}
	fmt.Println(len(counts), sum, most)
}
