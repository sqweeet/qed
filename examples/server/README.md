# HTTP server

A small HTTP/1.1 service in QED: notes over a JSON API, a page that uses it, and static files.

```sh
qedc run examples/server/main.qed -- --port 8080      # then open http://127.0.0.1:8080
curl -H 'Content-Type: application/json' -d '{"title":"buy milk"}' http://127.0.0.1:8080/api/notes
qedc test examples/server/main.qed
```

With TLS, which needs OpenSSL 3 or later (see the [guide](../../GUIDE.md#tls)):

```sh
qedc run examples/server/tls.qed -- --port 8443 --cert chain.pem --key key.pem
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
| `http/session.qed` | What is kept for a connection, and what outlives a failure |
| `http/files.qed` | Static files with `ETag` |
| `cli.qed` | The command line, for `main.qed` and `tls.qed` |
| `app/store.qed` | The notes, without threads or HTTP |
| `app/routes.qed` | Handlers and middleware |

## How it works

One thread accepts connections and parks them in a `Waiter`. A small pool of workers takes those that can go on. A worker does not wait for a client: it parks a connection that is idle, has sent half a request or does not read its answer, and keeps only the bytes that are left over. While there are at least as many workers as connections, a worker stays with its client for a millisecond after an answer, which saves the way through the `Waiter`. A closure belongs to one thread, so every worker builds its own router. The store is shared behind a mutex, the counters are atomic. A middleware takes a handler and returns a new one:

```qed
r.on("PATCH", "/api/notes/:id", watched(app, with_json(change_note(app.store.clone()))));
```

Every read and write has a deadline for the whole head, body or answer, so a client that sends one byte per second is cut off. A request that two servers could understand differently is refused: two lengths, a length together with chunks, a space before the colon.

## Limits

- A handler that takes long holds its worker, and there are only a few. Start more with `--workers` if handlers wait for something.
- Beyond `--connections` a client gets 503. The limit of open files of the system may be lower: then new clients wait on Linux until others leave, and macOS closes their connections.
- No HTTP/2, no compression and no ranges. Files and bodies are held in memory.
- A failed `assert`, a broken contract or a `panic` in a handler ends only its request: the client gets 500 and the connection closes. The request itself is freed, however large its body was. What the handler made stays allocated, together with about 2 KB of the server, so repair such a handler. A failure while a handler holds the lock of the store poisons it, and then every request for notes gets 500 until the server starts again. `/metrics` does not count failed requests.
- A failure in the code of the server itself, outside of a handler, is treated in the same way. If an answer has already begun, the connection only closes.
- A worker builds its routes again after a failure. If the routes themselves fail four times in a row, with a pause between the tries, the worker gives up. When no worker is left, the server ends with code 1.
- The store is lost when the program ends and takes 10,000 notes at most.

## Speed

| Request, connections | QED, requests/s | Go, requests/s | QED p50 / p99 | Go p50 / p99 | QED memory | Go memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `GET /health`, 4 | 180,640 | 86,160 | 0.02 / 1.0 ms | 0.04 / 7.1 ms | 1.2 MB | 14.7 MB |
| `GET /health`, 8 | 207,155 | 113,865 | 0.03 / 0.6 ms | 0.05 / 6.0 ms | 1.2 MB | 14.3 MB |
| `GET /health`, 64 | 219,163 | 143,633 | 0.25 / 1.4 ms | 0.28 / 41.2 ms | 1.2 MB | 15.4 MB |
| `GET /health`, 512 | 228,925 | 142,027 | 2.0 / 7.5 ms | 2.6 / 20.4 ms | 2.3 MB | 27.6 MB |
| `GET /health`, 1,500 | 210,690 | 131,759 | 6.4 / 15.5 ms | 8.6 / 46.6 ms | 2.6 MB | 57.0 MB |
| `GET /health`, 3,500 | 182,013 | 121,099 | 17.6 / 28.2 ms | 21.9 / 69.4 ms | 3.6 MB | 119.1 MB |
| `GET /api/notes`, 20 notes, 64 | 164,966 | 101,818 | 0.35 / 3.8 ms | 0.47 / 7.1 ms | 1.2 MB | 15.3 MB |
| `GET /style.css`, 64 | 145,295 | 83,087 | 0.29 / 5.2 ms | 0.62 / 13.3 ms | 1.2 MB | 14.9 MB |
| `PATCH /api/notes/1`, 64 | 169,815 | 107,578 | 0.33 / 4.7 ms | 0.43 / 7.2 ms | 1.2 MB | 15.9 MB |

With TLS:

| Request, connections | QED, requests/s | Go, requests/s | QED p50 / p99 | Go p50 / p99 | QED memory | Go memory |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `GET /health`, 4 | 124,644 | 68,963 | 0.03 / 0.6 ms | 0.05 / 3.0 ms | 8.5 MB | 15.0 MB |
| `GET /health`, 64 | 150,387 | 112,808 | 0.36 / 3.3 ms | 0.37 / 6.7 ms | 12.4 MB | 16.2 MB |
| `GET /health`, 512 | 136,052 | 112,754 | 3.2 / 19.3 ms | 3.0 / 64.3 ms | 39.6 MB | 38.6 MB |
| `GET /health`, 1,500 | 97,525 | 88,930 | 11.9 / 196 ms | 9.4 / 130 ms | 105.0 MB | 93.5 MB |
| `GET /health`, 3,500 | 65,798 | 56,885 | 28.8 / 449 ms | 24.5 / 421 ms | 235.4 MB | 218.6 MB |

Median of five runs of 3 seconds with keep-alive connections. 8 workers, Go 1.27.5, OpenSSL 3.5.5, a virtual Linux machine with 4 processors (Xeon, 2.9 GHz) that also ran the load generator `wrk`. A p99 belongs to the median run and changes a lot between runs. A run with TLS includes its handshakes, which weigh more the more connections there are. With TLS and many connections Go needs a little less memory and has the better p50.

The server before had one worker for each connection. It was about 12% faster with 4 connections (202,421) and 6% with 64 (231,426), but with 1,500 it fell to 43,352 requests/s and closed connections early.

These numbers are from before a failure of a handler was contained. That costs about 1% with 4 connections, 5% with 64 and 7% with 1,500 (200,418 instead of 216,412 requests/s, measured one after the other).

`bench/run.py` measures again, `bench/server.go` is the server it compares with. It has the same routes, limits, mutex and counters. `net/http` does more than ours:

- A handler may wait for as long as it likes. Each connection has a goroutine, and no pool of workers runs out.
- Each request has a context that ends when the client leaves.
- A `panic` in a handler ends only its connection, as here, but it unwinds: `defer` runs, locks can be opened and nothing leaks.
- Bodies and answers are streams, while ours are held in memory.
- With TLS it speaks HTTP/2.
