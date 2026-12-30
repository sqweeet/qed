// Hash map with int keys: insert, hit, miss, iterate, remove.
package main

import "fmt"

const N = 1000000

func next(x int) int { return (x*1103515245 + 12345) & 0x7FFFFFFFFFFF }

func main() {
	m := make(map[int]int)
	x := 42
	for i := range N {
		x = next(x)
		m[x] = i
	}
	sum, missing := 0, 0
	for range 3 {
		x = 42
		for range N {
			x = next(x)
			if v, ok := m[x]; ok {
				sum += v
			}
			if _, ok := m[x+1]; !ok {
				missing++
			}
		}
	}
	for key, value := range m {
		sum ^= key + value
	}
	x = 42
	for i := range N {
		x = next(x)
		if i%2 == 0 {
			delete(m, x)
		}
	}
	fmt.Println(len(m), sum, missing)
}
