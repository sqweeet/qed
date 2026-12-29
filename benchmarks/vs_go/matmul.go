// Product of two square matrices stored as rows.
package main

import "fmt"

func square(n int) [][]float64 {
	m := make([][]float64, n)
	for y := range m {
		m[y] = make([]float64, n)
	}
	return m
}

func matrix(n int, seed float64) [][]float64 {
	m := square(n)
	for y := range n {
		for x := range n {
			m[y][x] = seed * float64(y-x) * float64(y+x)
		}
	}
	return m
}

func multiply(a, b [][]float64) [][]float64 {
	n := len(a)
	c := square(n)
	for i := range n {
		for k := range n {
			x := a[i][k]
			for j := range n {
				c[i][j] += x * b[k][j]
			}
		}
	}
	return c
}

func main() {
	const n = 700
	seed := 1.0 / float64(n) / float64(n)
	c := multiply(matrix(n, seed), matrix(n, seed))
	fmt.Printf("%.6f %.6f\n", c[n/2][n/2], c[1][n-1])
}
