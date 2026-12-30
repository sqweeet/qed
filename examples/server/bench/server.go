// The same service with net/http: same routes, same limits, a mutex and a map.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"os/signal"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

type Note struct {
	ID    int    `json:"id"`
	Title string `json:"title"`
	Done  bool   `json:"done"`
}

type App struct {
	mu       sync.Mutex
	notes    map[int]Note
	last     int
	requests atomic.Int64
	errors   atomic.Int64
	log      bool
}

type recorder struct {
	http.ResponseWriter
	status int
}

func (r *recorder) WriteHeader(status int) {
	r.status = status
	r.ResponseWriter.WriteHeader(status)
}

func (a *App) watched(next http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		start := time.Now()
		rec := &recorder{w, 200}
		next(rec, r)
		a.requests.Add(1)
		if rec.status >= 400 {
			a.errors.Add(1)
		}
		if a.log {
			log.Printf("%s %q %d %v", r.Method, r.URL.Path, rec.status, time.Since(start))
		}
	}
}

func reply(w http.ResponseWriter, status int, value any) {
	data, err := json.Marshal(value)
	if err != nil {
		http.Error(w, err.Error(), 500)
		return
	}
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(status)
	w.Write(data)
}

func fail(w http.ResponseWriter, status int, why string) {
	reply(w, status, map[string]string{"error": why})
}

func (a *App) add(w http.ResponseWriter, r *http.Request) {
	var in struct{ Title string }
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20)).Decode(&in); err != nil {
		fail(w, 400, "invalid JSON")
		return
	}
	if len(in.Title) < 1 || len(in.Title) > 200 {
		fail(w, 422, "'title' has to be a text of 1 to 200 bytes")
		return
	}
	a.mu.Lock()
	if len(a.notes) >= 10000 {
		a.mu.Unlock()
		fail(w, 503, "the store is full")
		return
	}
	a.last++
	note := Note{ID: a.last, Title: in.Title}
	a.notes[note.ID] = note
	a.mu.Unlock()
	w.Header().Set("Location", fmt.Sprintf("/api/notes/%d", note.ID))
	reply(w, 201, note)
}

func (a *App) change(w http.ResponseWriter, r *http.Request) {
	var in struct {
		Title *string
		Done  *bool
	}
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20)).Decode(&in); err != nil {
		fail(w, 400, "invalid JSON")
		return
	}
	if in.Title != nil && (len(*in.Title) < 1 || len(*in.Title) > 200) {
		fail(w, 422, "'title' has to be a text of 1 to 200 bytes")
		return
	}
	id, _ := strconv.Atoi(r.PathValue("id"))
	a.mu.Lock()
	note, ok := a.notes[id]
	if ok {
		if in.Title != nil {
			note.Title = *in.Title
		}
		if in.Done != nil {
			note.Done = *in.Done
		}
		a.notes[id] = note
	}
	a.mu.Unlock()
	if !ok {
		fail(w, 404, "there is no such note")
		return
	}
	reply(w, 200, note)
}

func (a *App) list(w http.ResponseWriter, r *http.Request) {
	a.mu.Lock()
	out := make([]Note, 0, len(a.notes))
	for _, n := range a.notes {
		out = append(out, n)
	}
	a.mu.Unlock()
	sort.Slice(out, func(i, j int) bool { return out[i].ID < out[j].ID })
	reply(w, 200, out[:min(len(out), 100)])
}

func (a *App) get(w http.ResponseWriter, r *http.Request) {
	id, _ := strconv.Atoi(r.PathValue("id"))
	a.mu.Lock()
	note, ok := a.notes[id]
	a.mu.Unlock()
	if !ok {
		fail(w, 404, "there is no such note")
		return
	}
	reply(w, 200, note)
}

func main() {
	port := flag.Int("port", 8080, "")
	quiet := flag.Bool("quiet", false, "")
	root := flag.String("root", "examples/server/site", "")
	cert := flag.String("cert", "", "certificate, turns TLS on")
	key := flag.String("key", "", "key")
	flag.Parse()
	app := &App{notes: map[int]Note{}, log: !*quiet}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /health", app.watched(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		w.Write([]byte("ok\n"))
	}))
	mux.HandleFunc("GET /api/notes", app.watched(app.list))
	mux.HandleFunc("POST /api/notes", app.watched(app.add))
	mux.HandleFunc("PATCH /api/notes/{id}", app.watched(app.change))
	mux.HandleFunc("GET /api/notes/{id}", app.watched(app.get))
	mux.HandleFunc("GET /", app.watched(http.FileServer(http.Dir(*root)).ServeHTTP))
	server := &http.Server{Handler: mux, ReadHeaderTimeout: 5 * time.Second, ReadTimeout: 15 * time.Second,
		WriteTimeout: 15 * time.Second, IdleTimeout: 30 * time.Second, MaxHeaderBytes: 16384}
	listener, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", *port))
	if err != nil {
		log.Fatal(err)
	}
	scheme := "http"
	if *cert != "" {
		scheme = "https"
	}
	fmt.Printf("listening on %s://%s\n", scheme, listener.Addr())
	stop, cancel := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer cancel()
	go func() {
		serve := func() error { return server.Serve(listener) }
		if *cert != "" {
			serve = func() error { return server.ServeTLS(listener, *cert, *key) }
		}
		if err := serve(); !errors.Is(err, http.ErrServerClosed) {
			log.Fatal(err)
		}
	}()
	<-stop.Done()
	server.Shutdown(context.Background())
	fmt.Printf("stopped after %d requests\n", app.requests.Load())
}
