// Parses a document of 13 MB and walks all of it.
package main

import (
	"encoding/json"
	"fmt"
	"os"
)

type User struct {
	ID     int      `json:"id"`
	Name   string   `json:"name"`
	Score  float64  `json:"score"`
	Active bool     `json:"active"`
	Tags   []string `json:"tags"`
}

func main() {
	text, err := os.ReadFile("data.json")
	if err != nil {
		fmt.Println("no input")
		return
	}
	ids, score, tags, active := 0, 0.0, 0, 0
	for range 3 {
		var doc struct {
			Users []User `json:"users"`
		}
		if err := json.Unmarshal(text, &doc); err != nil {
			panic(err)
		}
		for _, u := range doc.Users {
			ids += u.ID
			score += u.Score
			if u.Active {
				active++
			}
			tags += len(u.Name)
			for _, t := range u.Tags {
				tags += len(t)
			}
		}
	}
	fmt.Printf("%d %.3f %d %d\n", ids, score, tags, active)
}
