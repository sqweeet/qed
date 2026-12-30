// Growing vectors of structs, read and changed through methods.
package main

import "fmt"

type Particle struct {
	x, y, dx, dy float64
	hits         int
}

func (p *Particle) step() {
	p.x += p.dx
	p.y += p.dy
	if p.x < 0 || p.x > 100 {
		p.dx = -p.dx
		p.hits++
	}
	if p.y < 0 || p.y > 100 {
		p.dy = -p.dy
		p.hits++
	}
}

func main() {
	hits, sum := 0, 0.0
	for range 10 {
		var all []Particle
		for i := range 200000 {
			v := float64(i % 1000)
			all = append(all, Particle{v / 10, v / 20, v / 700, 1 - v/500, 0})
		}
		for range 50 {
			for i := range all {
				all[i].step()
			}
		}
		for _, p := range all {
			hits += p.hits
			sum += p.x + p.y
		}
	}
	fmt.Printf("%d %.3f\n", hits, sum)
}
