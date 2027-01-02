#!/usr/bin/env python3
"""Requests per second of this server and of the same one in Go.

    qedc build examples/server/main.qed -o /tmp/qed_server
    go build -o /tmp/go_server examples/server/bench/server.go
    python3 examples/server/bench/run.py /tmp/qed_server /tmp/go_server

Needs `wrk`. The servers take turns, and the result is the median of the rounds.
"""
import json
import os
import re
import statistics
import subprocess
import sys
import tempfile
import urllib.request

ROUNDS, SECONDS = 5, 4
PATCH = """wrk.method = "PATCH"
wrk.body = '{"title":"buy milk","done":true}'
wrk.headers["Content-Type"] = "application/json"
"""
CASES = [("GET /health", "/health", 64, None), ("GET /api/notes (20 notes)", "/api/notes", 64, None),
         ("GET /style.css", "/style.css", 64, None), ("PATCH /api/notes/1", "/api/notes/1", 64, PATCH),
         ("GET /health, 512 connections", "/health", 512, None)]


def measure(server, path, connections, script):
    # The servers print their address, and both take a port from the system.
    run = subprocess.Popen([server, "--port", "0", "--quiet"], stdout=subprocess.PIPE, text=True)
    base = run.stdout.readline().split()[-1]
    for i in range(20):
        note = json.dumps({"title": f"note {i}"}).encode()
        urllib.request.urlopen(urllib.request.Request(base + "/api/notes", note, {"Content-Type": "application/json"}))
    command = ["wrk", "-t2", f"-c{connections}", f"-d{SECONDS}s", "--latency"]
    with tempfile.NamedTemporaryFile("w", suffix=".lua") as lua:
        if script:
            lua.write(script)
            lua.flush()
            command += ["-s", lua.name]
        out = subprocess.run(command + [base + path], capture_output=True, text=True, check=True).stdout
    with open(f"/proc/{run.pid}/status") as status:
        memory = int(re.search(r"VmHWM:\s+(\d+)", status.read())[1]) / 1024
    run.terminate()
    run.wait(60)
    rate = float(re.search(r"Requests/sec:\s+([\d.]+)", out)[1])
    p99 = re.search(r"99%\s+(\S+)", out)[1]
    errors = re.search(r"(Socket errors|Non-2xx).*", out)
    return rate, p99, memory, errors[0] if errors else ""


def main():
    servers = sys.argv[1:]
    for name, path, connections, script in CASES:
        results = {server: [] for server in servers}
        for _ in range(ROUNDS):
            for server in servers:
                results[server].append(measure(server, path, connections, script))
        for server, runs in results.items():
            rates = sorted(r[0] for r in runs)
            middle = min(runs, key=lambda r: abs(r[0] - statistics.median(rates)))
            print(f"{name:30} {os.path.basename(server):12} {statistics.median(rates):9.0f}/s "
                  f"({rates[0]:.0f}-{rates[-1]:.0f})  p99 {middle[1]:>8}  {middle[2]:5.1f} MB  {middle[3]}", flush=True)


main()
