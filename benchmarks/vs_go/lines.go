// Reads a log of a million lines, splits every line and adds up a column per user.
package main

import (
	"bufio"
	"fmt"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
)

func main() {
	file, err := os.Open("data.log")
	if err != nil {
		fmt.Println("no input")
		return
	}
	defer file.Close()
	bytes := make(map[string]int)
	errors := 0
	in := bufio.NewScanner(file)
	for in.Scan() {
		fields := strings.Split(in.Text(), " ")
		if len(fields) < 4 {
			continue
		}
		if fields[2] == "ERROR" {
			errors++
		}
		n, _ := strconv.Atoi(fields[3])
		bytes[fields[1]] += n
	}
	names := slices.Sorted(maps.Keys(bytes))
	fmt.Println(len(names), errors)
	for _, name := range names[:5] {
		fmt.Println(name, bytes[name])
	}
}
