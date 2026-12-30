// Sorts ints, floats, strings, and structs with a comparator.
package main

import (
	"fmt"
	"slices"
)

type Person struct{ id, age int }

func main() {
	const n = 1000000
	x := 1
	ints, floats, people := make([]int, n), make([]float64, n), make([]Person, n)
	for i := range n {
		x = (x * 48271) % 2147483647
		ints[i] = x
		floats[i] = float64(x)/1000 - 500000
		people[i] = Person{i, x % 1000}
	}
	var names []string
	for i := range n / 4 {
		names = append(names, fmt.Sprintf("user%d", ints[i]%1000000))
	}
	slices.Sort(ints)
	slices.Sort(floats)
	slices.Sort(names)
	slices.SortStableFunc(people, func(a, b Person) int { return a.age - b.age })
	fmt.Println(ints[0], ints[n/2], ints[n-1])
	fmt.Printf("%.3f %.3f\n", floats[0], floats[n/2])
	fmt.Println(names[0], names[len(names)/2])
	fmt.Println(people[0].id, people[n/2].id, people[n-1].id)
}
