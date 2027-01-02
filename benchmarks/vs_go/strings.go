// Builds, splits, joins, searches and changes text.
package main

import (
	"fmt"
	"strconv"
	"strings"
)

func main() {
	total := 0
	for range 10 {
		var b strings.Builder
		for i := range 200000 {
			b.WriteString("item")
			b.WriteString(strconv.Itoa(i))
			if i%3 == 0 {
				b.WriteString(" ; ")
			} else {
				b.WriteString(",")
			}
		}
		parts := strings.Split(b.String(), ",")
		for _, p := range parts {
			if strings.Contains(p, ";") {
				total++
			}
			total += len(p)
		}
		joined := strings.Join(parts, "|")
		total += len(strings.ReplaceAll(joined, "item1", "x")) + strings.Count(strings.ToUpper(joined), "ITEM9")
	}
	// Short strings, each made from two others.
	last := ""
	for i := range 2000000 {
		name := "k" + strconv.Itoa(i)
		if name > last {
			last = name
		}
	}
	fmt.Println(total, last)
}
