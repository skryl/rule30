"""Westbound Rule 30 flights and an external cyclic tag observer.

Only a raw break position per launch is passed to the observer. No
appointment list, seed, input length or clock exponent is passed to it.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.general.rule30.rule30 import Row, binary


JOBS = ((("0",), "1"), (("1",), "1"), (("10", ""), "1"), (("", "1", ""), "01"))
ROOT = REPO_ROOT


def pack(word):
    value = 0
    for b in reversed(binary(word)):
        value = 8*value+(3 if b == "1" else 5)
    return value


def install(tape):
    """Translate the entire ordinary singleton row after 1+pack(tape) ticks."""
    age = 1+pack(tape)
    if age > 16384:
        raise ValueError("full seed exceeds the small replay budget")
    state = 1
    for _ in range(age):
        state = (state << 2) ^ ((state << 1) | state)
    return Row(f"{state:0{2*age+1}b}"[::-1], 15-2*age)


def compile_runner(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_flights.cpp"), "-o", str(path)], check=True)


def fly(exe, rows, count, backend="auto"):
    if len(rows) != 4 or not 1 <= count <= (1 << 25):
        raise ValueError("four rows and a positive replay budget up to 2^25 required")
    request = []
    for row in rows:
        if row.right != "0" or row.start+len(row.data) != 16 or row[15] != 1:
            raise ValueError("need a high at 15 and blank eastern exterior")
        word = sum(row[j-112] << j for j in range(128))
        request.append(f"{word % (1 << 64)} {word >> 64}")
    result = run([exe, backend, str(count)], input=("\n".join(request)+"\n").encode(),
                 stdout=PIPE, check=True).stdout
    name, body = result.split(b"\n", 1)
    if len(body) != 4*count or 255 in body:
        raise RuntimeError("incomplete physical flight data")
    return name.decode(), tuple(body[i*count:(i+1)*count] for i in range(4))


class OutOfRange(Exception):
    """The finite simulation ended before the next certificate."""


@dataclass(frozen=True)
class Visit:
    command: int
    trial: int
    head: str
    end: int
    tail: int
    selected: int | None
    reply: int | None


def observe(rules, breaks, commands=6):
    """Read each failure stream. Only the chosen rule table is precomputed.

    The survey and level calibration can use later recorded launches.
    This is an offline external reader. The signed cursor turns below
    take one step for each recorded launch, irrespective of its rank.
    """
    if not rules or commands < 1:
        raise ValueError("need a nonempty table and a positive command budget")
    rules = tuple(binary(rule) for rule in rules)

    def flight(n):
        if not 0 <= n < len(breaks):
            raise OutOfRange
        return breaks[n]

    def after(n, threshold):
        while True:
            n += 1
            if flight(n) >= threshold:
                return n

    @lru_cache(None)
    def climb(s):
        i = after(-1, s+1)
        j = after(i, s+1)
        return min(flight(i), flight(j))

    def up(s, count):
        for _ in range(count):
            s = climb(s)
        return s

    def read(n, level):
        s = flight(n)
        if s == level:
            return "E"
        if s == climb(level):
            return "0"
        if s == climb(climb(level)):
            return "1"
        raise AssertionError("break is outside the three possible levels")

    def first_pass(n, s):
        t = after(n, s)
        if flight(t) <= s:
            raise AssertionError("first returning flight did not pass")
        return t

    def survey():
        n = level = 0
        while read(n, level) != "E":
            n = first_pass(n, flight(n))
            level = up(level, 3)
        return level

    def select(n, tail, word):
        if not word:
            return n
        x = 0
        while True:
            x += 1
            n += 1
            if flight(n) >= tail:
                break
        n = after(n, tail)
        for _ in range(pack(word)//2):
            while True:
                x -= 1
                n += 1
                if flight(n) >= tail:
                    break
        if x >= 0:
            raise AssertionError("cursor did not pass the origin")
        while x < 0:
            x += 1
            n += 1
            flight(n)
        return n

    records = []
    try:
        tail = survey()
        n = level = 0
        for i in range(commands):
            head = read(n, level)
            s = flight(n)
            if (s >= tail) != (head == "E"):
                raise AssertionError("tail collision and decoded head differ")
            if head == "E":
                records.append(Visit(i, n, head, s, tail, None, None))
                return records, "empty"
            word = rules[i % len(rules)] if head == "1" else ""
            selected = select(n, tail, word)
            if flight(selected) != s:
                raise AssertionError("selected arrival changed the head")
            reply = first_pass(selected, s)
            records.append(Visit(i, n, head, s, tail, selected, reply))
            n = reply
            level = up(level, 3)
            tail = up(tail, 3*len(word))
        return records, "command limit"
    except OutOfRange:
        return records, "launch limit"


def replay(exe, launches=1 << 18, commands=6, backend="auto"):
    mode, streams = fly(exe, [install(w) for _, w in JOBS], launches, backend)
    result = []
    for (rules, tape), stream in zip(JOBS, streams):
        records, status = observe(rules, stream, commands)
        # Independent reference check, only after the physical reader returns.
        for i, rec in enumerate(records):
            if rec.head != (tape[:1] or "E"):
                raise AssertionError("wrong raw symbol")
            tape = tape[1:]+(rules[i % len(rules)] if tape[:1] == "1" else "")
        result.append((records, status))
    return mode, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--launches", type=int, default=1 << 18)
    parser.add_argument("--commands", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"flights"
        compile_runner(exe)
        mode, rows = replay(exe, args.launches, args.commands, args.backend)
        print(mode)
        for job, (events, reason) in zip(JOBS, rows):
            print(job, reason)
            for event in events:
                print(" ", event)
