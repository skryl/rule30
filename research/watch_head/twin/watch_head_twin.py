"""An all-tick alarm for two independent initial letters.

The input family has four substitution words of each length 4n+2.
Two-tick commands form the inverse-prepared prefix. Raw Queue commands
then consume both original terminal bits. The only alarm is 000101101
at sites -7..1, from installation onward.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.sentry.watch_head_sentry import CORE
from research.watch_head.sieve.watch_head_sieve import number
from research.watch_head.sieve_blocks.watch_head_sieve_blocks import INVERSE
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE

PROGRAM = Program(("1", "1", "", "0", "1"))
HEAD = number("1" + "".join(PROGRAM.rules) + "1")
ALARM = "000101101"
SPACER = 0x2499A
PAIRS = ("00", "01", "10", "11")


def tape(n, pair):
    if n < 0 or pair not in PAIRS:
        raise ValueError("expected a nonnegative count and two bits")
    for _ in range(n):
        pair = ("10000" if pair[-1] == "1" else "00010") + pair[:-1]
    return pair


def index(n, i):
    for j in range(n):
        i = 0 if i == 4*j+1 else i+5
    return i


def upper(pair):
    return evolve(HEAD << 17, 1+4*launch(0, pair))


def destination(pair):
    return f"{CORE | SPACER << 28 | upper(pair) << 47:070b}"[::-1]


def encode(word):
    n, k = divmod(len(binary(word)), 4)
    if k != 2:
        raise ValueError("expected a substitution tape")
    pair = "".join(word[index(n, i)] for i in (0, 1))
    if word != tape(n, pair):
        raise ValueError("uncovered tape")
    descending = destination(pair)[::-1] + LEFT*n
    data = bytearray(number(descending).to_bytes((len(descending)+7)//8, "little"))
    for _ in range(10*n):
        carry = 0
        for i, byte in enumerate(data):
            data[i] = INVERSE[carry + byte]
            carry = (data[i] >> 6) << 8
    bits = f"{int.from_bytes(data, 'little'):0{8*len(data)}b}"[::-1]
    return Row(bits[:70+145*n][::-1], 1-155*n, LEFT)


def decode(right, band):
    k, offset = divmod(70-right, 2)
    if offset or k < 0 or len(band) != 23:
        raise ValueError("not a prefix command boundary")
    top = evolve(number(band), 2*k)
    a = (top >> 14) & 1
    b = 1 ^ ((top >> 7) & 1) ^ a
    blocks, phase = divmod(-k, 5)
    return list(PROGRAM.states(tape(-blocks, f"{a}{b}"), phase))[-1]


@dataclass(frozen=True)
class Record:
    pair: str
    prior_appends: int
    launch: int
    mark_step: int | None
    mark_time: int | None
    sender: tuple[int, int] | None
    edited: bool
    early_01: int | None
    flag: int | None
    first_alarm: int | None
    stable: int | None


def replay(word, edited=False, backend="auto"):
    row = encode(word)
    n = len(word)//4
    entry = 10*n
    source = list(PROGRAM.states(word, 5*n+2))
    pair = source[5*n][1]
    if edited and pair == "00":
        raise ValueError("no terminal write")
    mark = next((j for j, (p, w) in enumerate(source)
                 if p == 2 and w.startswith("1")), None)
    age = launch(0, pair)
    first = 4*(launch(3, source[5*n+1][1])-age)
    second = 4*(launch(6, source[5*n+2][1])-age)
    write = first if pair[0] == "1" else second
    sender = None if pair == "00" else (entry+write, 48+write)
    windows = [(t, -7, 36) for t in range(entry+21001)]
    windows.extend((2*j, 48-entry, 23+entry) for j in range(5*n+1))
    windows.append((entry, 1, 70))
    taps = sorted({0, 3, first, second})
    windows.extend((entry+t, 48+t, 23) for t in taps)
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=sender if edited else None)
    values = dict(zip(windows, raw, strict=True))
    for j in range(5*n+1):
        line = values[2*j, 48-entry, 23+entry]
        last = line.rfind("1")
        if decode(48-entry+last, line[last-22:last+1]) != source[j]:
            raise AssertionError(("command", j))
    count = sum(len(PROGRAM.rules[p]) for p, w in source[:5*n] if w[0] == "1")
    if count != n or values[entry, 1, 70] != destination(pair):
        raise AssertionError("prefix")
    top = upper(pair)
    if evolve(top, 3) >> 17 != HEAD or evolve(top, 512) != top ^ 1:
        raise AssertionError("raw header or tap")
    for t in taps:
        if edited and t > write:
            continue
        if number(values[entry+t, 48+t, 23]) != evolve(top, t):
            raise AssertionError(("moving Queue", t))
    if sender:
        if (evolve(top, write) & 1) != 1:
            raise AssertionError("sender")
        if evolve(top, write-512) ^ evolve(top, write) != 1:
            raise AssertionError("changed end")
    trace = [values[t, -7, 36] for t in range(entry+21001)]
    alarm = next((t for t, x in enumerate(trace) if x[:9] == ALARM), None)
    raw = next((t for t, x in enumerate(trace[:entry]) if x[7:9] == "01"), None)
    after = next((t for t in range(entry, len(trace)) if trace[t][7:9] == "01"), len(trace))
    flag = next((t for t in range(entry, len(trace)) if trace[t][32:36] == "0110"), None)
    safe = next((t for t in range(entry, after, 10)
                 if number(trace[t][8:21]) in STABLE), None)
    return mode, Record(pair, count, entry, mark, entry+second if mark else None,
                        sender, edited, raw, flag, alarm, safe)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--groups", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for key in PAIRS:
        data = tape(args.groups, key)
        print(data, *replay(data, backend=args.backend))
        if args.diagnostic and key != "00":
            print(*replay(data, True, args.backend))
