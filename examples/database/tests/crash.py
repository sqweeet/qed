#!/usr/bin/env python3
"""Kills qedb with SIGKILL while it writes and checks what is in the file afterwards.

    python3 tests/crash.py QEDB [--seed N] [--kills N]

Transaction number k moves money between accounts and writes k to the table `log`. After the kill
all transactions that were confirmed have to be there, and at most one more, each one complete.
With --damage the test also cuts the log or changes a byte near its end, like a crash of the
machine can do. Then the last transactions may be missing, but never a part of one.
"""
import argparse
import os
import random
import subprocess
import tempfile
import time

ACCOUNTS = 300


def ask(program, path, sql):
    run = subprocess.run([program, path], input=sql, text=True, capture_output=True)
    if run.returncode != 0:
        raise SystemExit(f"{sql}\n{run.stderr}")
    return run.stdout.split()


def transaction(r, number):
    lines = ["BEGIN;"]
    for _ in range(r.choice([1, 5, 60])):
        a, b, amount = r.randrange(ACCOUNTS), r.randrange(ACCOUNTS), r.randrange(100)
        lines.append(f"UPDATE accounts SET balance = balance - {amount} WHERE id = {a};")
        lines.append(f"UPDATE accounts SET balance = balance + {amount} WHERE id = {b};")
    lines.append(f"INSERT INTO log VALUES ({number}, '{'x' * r.randrange(300)}');")
    if number % 7 == 0:
        lines.append(f"DELETE FROM log WHERE id < {number - 200};")
    lines.append(f"COMMIT; SELECT {number};")
    return "\n".join(lines) + "\n"


def main():
    options = argparse.ArgumentParser()
    options.add_argument("program")
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--kills", type=int, default=20)
    options.add_argument("--damage", action="store_true")
    options = options.parse_args()
    r = random.Random(options.seed)
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "db")
        ask(options.program, path, f"""
            CREATE TABLE accounts (id INTEGER PRIMARY KEY, balance INTEGER);
            CREATE INDEX by_balance ON accounts (balance);
            CREATE TABLE log (id INTEGER PRIMARY KEY, note TEXT UNIQUE);
            DROP INDEX auto_log_note;
            INSERT INTO accounts VALUES {', '.join(f'({i}, 1000)' for i in range(ACCOUNTS))};
            INSERT INTO log VALUES (0, 'start');""")
        done = 0
        lost = 0
        for _ in range(options.kills):
            shell = subprocess.Popen([options.program, "--cache", str(r.choice([16, 24, 2000])), path],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            stop = time.time() + r.uniform(0.01, 0.4)
            confirmed = done
            # A few transactions wait in the pipe, so the kill comes in the middle of the work.
            for number in range(done + 1, done + 4):
                shell.stdin.write(transaction(r, number))
            shell.stdin.flush()
            sent = done + 3
            while time.time() < stop:
                confirmed = int(shell.stdout.readline())
                sent += 1
                shell.stdin.write(transaction(r, sent))
                shell.stdin.flush()
            time.sleep(r.uniform(0, 0.004))
            shell.kill()
            for line in shell.stdout:
                confirmed = int(line) if line.endswith("\n") else confirmed
            shell.wait()
            try:
                shell.stdin.close()
            except BrokenPipeError:
                pass
            wal = path + "-wal"
            if options.damage and os.path.getsize(wal) > 100:
                size = os.path.getsize(wal)
                with open(wal, "r+b") as f:
                    at = max(40, size - r.randrange(1, 30000))
                    if r.random() < 0.5:
                        f.truncate(at)
                    else:
                        f.seek(at)
                        old = f.read(1)[0]
                        f.seek(at)
                        f.write(bytes([old ^ 0x55]))
            last, total, count = map(int, ask(options.program, path, "SELECT max(id) FROM log; SELECT sum(balance) FROM accounts; SELECT count(*) FROM accounts;"))
            check = ask(options.program, path, ".check\n")
            if check[0] != "ok," or total != ACCOUNTS * 1000 or count != ACCOUNTS:
                raise SystemExit(f"after transaction {last}: {check}, {count} accounts with {total}")
            if last > confirmed + 1 or last < confirmed and not options.damage:
                raise SystemExit(f"{confirmed} transactions were confirmed, the file has {last}")
            lost += max(0, confirmed - last)
            done = last
        print(f"{options.kills} kills, {done} transactions, {lost} lost by damage to the log")


if __name__ == "__main__":
    main()
