# HTTP server

A small HTTP/1.1 service in QED: notes over a JSON API, a page that uses it, and static files.

```sh
qedc run examples/server/main.qed -- --port 8080      # then open http://127.0.0.1:8080
curl -H 'Content-Type: application/json' -d '{"title":"buy milk"}' http://127.0.0.1:8080/api/notes
qedc test examples/server/main.qed
```

Options: `--host`, `--port` (0 lets the system choose), `--workers` (twice the processors), `--connections` (open at once, 10,000), `--root` (the static files), `--timeout` in milliseconds, `--quiet`. Ctrl+C or `SIGTERM` stops it: requests that have begun are answered first.

| Path | Methods |
| --- | --- |
| `/api/notes` | `GET` with `?after=ID&limit=N`, `POST {"title": "..."}` |
| `/api/notes/:id` | `GET`, `PATCH {"title": "...", "done": true}`, `DELETE` |
| `/health`, `/metrics`, `/hello/:name` | `GET` |
| everything else | files from `site/` |

| File | Contents |
| --- | --- |
| `http/request.qed` | Strict parser for the request line and headers |
| `http/input.qed` | Reads requests and bodies as far as they have arrived, with limits |
| `http/response.qed`, `http/date.qed` | Builds responses |
| `http/router.qed` | Paths with parameters, closures as handlers |
| `http/server.qed` | Accepts, workers, parked connections, keep-alive and shutdown |
| `http/files.qed` | Static files with `ETag` |
| `app/store.qed` | The notes, without threads or HTTP |
| `app/routes.qed` | Handlers and middleware |

## How it works

One thread accepts connections and parks them in a `Waiter`. A small pool of workers takes those that can go on. A worker never waits for a client: it parks a connection that is idle, has sent half a request or does not read its answer, and keeps only the bytes that are left over. A closure belongs to one thread, so every worker builds its own router. The store is shared behind a mutex, the counters are atomic. A middleware takes a handler and returns a new one:

```qed
r.on("PATCH", "/api/notes/:id", watched(app, with_json(change_note(app.store.clone()))));
```

Every read and write has a deadline for the whole head, body or answer, so a client that sends one byte per second is cut off. A request that two servers could understand differently is refused: two lengths, a length together with chunks, a space before the colon.

## Limits

- A handler that takes long holds its worker, and there are only a few. Start more with `--workers` if handlers wait for something.
- Beyond `--connections` a client gets 503. The limit of open files of the system may be lower: then new clients wait until others leave.
- No TLS, no HTTP/2, no compression and no ranges. Files and bodies are held in memory.
- A failed `assert`, a broken contract or a `panic` in a handler ends the whole program, not only the request.
- The store is lost when the program ends and takes 10,000 notes at most.

## Speed

| Request | QED, requests/s | Go, requests/s | QED p99 | Go p99 | QED memory | Go memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `GET /health` | 232,004 | 144,374 | 2.8 ms | 6.9 ms | 4.3 MB | 15.8 MB |
| `GET /api/notes`, 20 notes | 164,509 | 99,487 | 17.6 ms | 6.7 ms | 4.3 MB | 15.7 MB |
| `GET /style.css` | 147,773 | 83,924 | 4.9 ms | 9.2 ms | 4.3 MB | 15.4 MB |
| `PATCH /api/notes/1` | 179,803 | 112,144 | 22.1 ms | 7.5 ms | 4.3 MB | 15.7 MB |
| `GET /health`, 512 connections | 180,716 | 139,659 | 27.8 ms | 21.7 ms | 4.4 MB | 29.1 MB |

Median of five runs of 4 seconds with 64 keep-alive connections, unless noted. Go 1.27.5, 512 workers, a virtual Linux machine with 4 processors (Xeon, 2.9 GHz) that also ran the load generator `wrk`. The requests per second repeat well. The p99 of QED does not: in three measurements it was 8 to 22 ms for `PATCH` and 6 to 28 ms with 512 connections. Where requests wait for the mutex, it was always worse than that of Go. With more connections than workers, QED closes connections early and falls behind.

`bench/run.py` measures again, `bench/server.go` is the server it compares with. It has the same routes, limits, mutex and counters, but `net/http` does more for each request: a context, a goroutine per connection, HTTP/2 when TLS is on.
