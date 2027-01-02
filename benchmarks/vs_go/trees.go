// Binary trees: many small allocations that live for different times.
package main

import "fmt"

type Tree struct{ left, right *Tree }

func build(depth int) *Tree {
	if depth == 0 {
		return &Tree{}
	}
	return &Tree{build(depth - 1), build(depth - 1)}
}

func (t *Tree) count() int {
	if t.left == nil {
		return 1
	}
	return 1 + t.left.count() + t.right.count()
}

func main() {
	const deepest = 18
	fmt.Println("stretch", build(deepest+1).count())
	kept := build(deepest)
	for depth := 4; depth <= deepest; depth += 2 {
		rounds := 1 << (deepest - depth + 4)
		nodes := 0
		for range rounds {
			nodes += build(depth).count()
		}
		fmt.Println(rounds, depth, nodes)
	}
	fmt.Println("kept", kept.count())
}
