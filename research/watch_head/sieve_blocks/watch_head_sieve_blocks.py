"""A stationary Sieve alarm after n unmarked nonempty appends.

The three-phase program appends 1, 0, 0. Phase 1 is marked.
Only the two substitution words of each odd length are covered.
The physical prefix has 16 ticks per command. The remaining singleton
runs on the four-tick Queue. No detector strobe or edits are required.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.sieve.watch_head_sieve import BASE, GUARD, RAW, number
from research.watch_head.sieve_driven.watch_head_sieve_driven import SPACER
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE

PROGRAM = Program(("1", "0", "0"))
HEAD = number("1" + header(PROGRAM) + "1")


def tape(n, bit):
    if n < 0 or bit not in ("0", "1"):
        raise ValueError("expected a nonnegative count and one bit")
    for _ in range(n):
        bit = ("100" if bit[-1] == "1" else "001") + bit[:-1]
    return bit


def address(n):
    i = 0
    for j in range(n):
        i = 0 if i == 2*j else i + 3
    return i


def upper(bit):
    return evolve(HEAD << 10, 1 + 4*launch(0, bit))


def destination(bit):
    return f"{BASE | SPACER << 26 | upper(bit) << 45:063b}"[::-1]


def inverse_byte(a, y):
    """Inverse Rule 30 on eight cells, from the rightmost site down."""
    for j in range(8):
        a |= ((y >> j & 1) ^ int(a >> j & 3 != 0)) << (j+2)
    return a >> 2


INVERSE = tuple(inverse_byte(i >> 8, i & 255) for i in range(1024))


def encode(word):
    n = len(binary(word)) // 2
    if not word or len(word) % 2 == 0 or word != tape(n, word[address(n)]):
        raise ValueError("expected a substitution tape")
    return layout(n, word[address(n)])


def layout(n, bit):
    # All nonconstant data in the destination come from one input site.
    high_first = destination(bit)[::-1] + (LEFT * (5*n))[:744*n]
    data = bytearray(number(high_first).to_bytes((len(high_first)+7)//8, "little"))
    for _ in range(48*n):
        pair = 0
        for i, byte in enumerate(data):
            data[i] = INVERSE[pair+byte]
            pair = (data[i] >> 6) << 8
    bits = f"{int.from_bytes(data, 'little'):0{8*len(data)}b}"[::-1]
    return Row(bits[:63+696*n][::-1], 1-744*n, LEFT)


def decode(right, wire):
    """The two observed cells determine the full unmarked source state."""
    k, offset = divmod(63-right, 16)
    if offset or k < 0:
        raise ValueError("not a prefix command boundary")
    blocks, phase = divmod(-k, 3)
    return list(PROGRAM.states(tape(-blocks, wire), phase))[-1]


@dataclass(frozen=True)
class Record:
    appends: int
    wire: str
    first_mark: int | None
    queue_launch: int
    write_tick: int | None
    edited: bool
    early_raw: tuple[int, ...]
    first_alarm: int | None
    stable: int | None


def replay(word, edited=False, backend="auto"):
    row = encode(word)
    n = len(word) // 2
    bit = word[address(n)]
    if edited and bit != "1":
        raise ValueError("no final one to change")
    entry = 48*n
    write = (entry+196, 242)
    windows = [(t, 0, 34) for t in range(entry+4201)]
    # The initial right bound is 63. Read through the moving front.
    windows.extend((16*j, 53-entry, 11+entry) for j in range(3*n+1))
    windows.extend((entry+t, 46+t, 18) for t in (0, 3, 4, 12, 132, 195, 196))
    windows.append((entry, 1, 63))
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=write if edited else None)
    values = dict(zip(windows, raw, strict=True))
    states = list(PROGRAM.states(word, 3*n+1))
    for j in range(3*n+1):
        band = values[16*j, 53-entry, 11+entry]
        last = band.rfind("1")
        if last < 10 or decode(53-entry+last, band[last-10]) != states[j]:
            raise AssertionError(("command", j))
    appends = sum(w[0] == "1" for phase, w in states[:3*n])
    mark = next((j for j, (p, w) in enumerate(states)
                 if p == 1 and w.startswith("1")), None)
    if appends != n or states[3*n] != (0, bit):
        raise AssertionError("prefix")
    if values[entry, 1, 63] != destination(bit):
        raise AssertionError("destination")
    top = upper(bit)
    for t in (0, 3, 4, 12, 132, 195, 196):
        if number(values[entry+t, 46+t, 18]) != evolve(top, t):
            raise AssertionError(("queue", t))
    if evolve(top, 3) >> 10 != HEAD or evolve(top, 64) != top ^ 1:
        raise AssertionError("header or tap")
    if bit == "1" and evolve(top, 196) != evolve(HEAD << 10, 1+4*launch(3, "1")):
        raise AssertionError("write")
    trace = [values[t, 0, 34] for t in range(entry+4201)]
    alarm = next((t for t, x in enumerate(trace) if x[7:34] == GUARD), None)
    contacts = tuple(t for t, x in enumerate(trace[:entry]) if x[22:27] == RAW)
    end = next((t for t in range(entry, len(trace)) if trace[t][:2] == "01"), len(trace))
    safe = next((t for t in range(entry, end, 10)
                 if number(trace[t][1:14]) in STABLE), None)
    return mode, Record(appends, bit, mark, entry, write[0] if mark else None,
                        edited, contacts, alarm, safe)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for b in "01":
        data = tape(args.blocks, b)
        print(data, *replay(data, backend=args.backend))
    if args.diagnostic:
        print(*replay(tape(args.blocks, "1"), True, args.backend))
