"""Variable-length cyclic-tag packets and a fixed Rule 30 conjunction receiver."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.double_relay_bobbin_track.pulse_slot.double_relay_bobbin_track_pulse_slot import listen
from research.general.rule30.rule30 import Row, binary


def double(word):
    return "".join(b + "0" for b in word)


def mark(j):
    return "0"*j + "1" + "0"*(15-j)


X, Y, A, B = "10000000", "0100", "0010", "00010000"
BASE = (A, B*2, X*3, Y, "", B*3, X*2, "")
ODD = ("00", mark(9), "00", "0"*14, "", double(X), mark(15), double(X+Y))
RULES = tuple(bitstring for e, o in zip(BASE, ODD) for bitstring in (double(e), o))


def encode(left, right):
    if len(left) != len(right):
        raise ValueError("the two input streams must have the same length")
    return "".join(f"0{a}0{b}0{1-int(a)}01" + "0"*8
                   for a, b in zip(binary(left), binary(right))) + mark(13)


def records(tape):
    raw = binary(tape)[:-16]
    a, b = raw[1::16], raw[3::16]
    if encode(a, b) != tape:
        raise ValueError("invalid literal record or trailer")
    return tuple((int(x), int(y)) for x, y in zip(a, b))


@dataclass(frozen=True)
class Source:
    packets: str
    writes: tuple[tuple[int, str], ...]
    banks: tuple[tuple[int, str], ...]
    halted: bool


def source(tape, rounds=6):
    """Execute literal FIFO commands, retaining one sample per paired sweep."""
    records(tape)
    if rounds < 0:
        raise ValueError("negative number of counter rounds")
    count, fifo = 0, deque(tape)
    writes = []

    def sweep(log=False):
        nonlocal count
        for _ in range(len(fifo)):
            if fifo.popleft() == "1":
                issued = RULES[count % 16]
                if log and count % 16 != 15:
                    writes.append((count, issued))
                fifo.extend(issued)
            count += 1

    sweep()
    packets = "".join(fifo)
    sweep(True)
    banks = [(count % 16, "".join(fifo))]
    for _ in range(rounds):
        if not fifo:
            break
        sweep()
        sweep()
        banks.append((count % 16, "".join(fifo)))
    return Source(packets, tuple(writes), tuple(banks), not fifo)


def starts(pairs):
    """One operation per packet, reserving a second slot iff b is set."""
    t = 0
    for a, b in pairs:
        yield t, a, b
        t += 560*(1+b)


def board(tape, right="0"):
    """Install two separate pulse positions. No source evaluation or joint test."""
    pairs = records(tape)
    width = 2240*sum(1+b for _, b in pairs)
    center = (1 << width)-1
    for t, a, b in starts(pairs):
        for offset in (460, 480+6*a, 504, 523+2*b, 547):
            center ^= 257 << (t+offset)
    bits = []
    east = 0
    for _ in range(width):
        bits.append(str(center & 1))
        east, center = center, (center >> 1) ^ (center | east)
    return Row("".join(bits[::-1])+"01", 1-width, "10", right)


@dataclass(frozen=True)
class Delivery:
    first: int
    last: int
    pair: tuple[int, int]
    alarm: bool


def receive(column):
    """Recover all complete packets using only the raw site-two column."""
    binary(column)
    marks = [i for i in range(len(column)-2) if column[i:i+3] == "110"]
    groups = []
    for i in marks:
        if not groups or i-groups[-1][-1] > 18:
            groups.append([])
        groups[-1].append(i)
    return tuple(Delivery(g[0], g[-1], (int(g[0]+26 in g), int(g[0]+65 in g)),
                          g[0]+95 not in g)
                 for g in groups if g[-1]+20 < len(column) and g[0]+97 < len(column))


@dataclass(frozen=True)
class Orbit:
    alarms: tuple[int, ...]
    generated: tuple[tuple[int, int], ...]
    deliveries: tuple[Delivery, ...]
    column: str


def replay(tape, *, edits=None, right="0", extra=0):
    """Edits map (packet index, operand 0 or 1) to a replacement physical bit."""
    row = board(tape, right)
    pairs = records(tape)
    edits = {} if edits is None else dict(edits)
    if extra < 0 or any(not 0 <= i < len(pairs) or j not in (0, 1) or c not in (0, 1)
                        for (i, j), c in edits.items()):
        raise ValueError("invalid horizon, edit index or replacement")
    pins = {t+s: (i, j) for i, (t, _, _) in enumerate(starts(pairs))
            for j, s in enumerate((506, 535))}
    end = 560*sum(1+b for _, b in pairs)+20+extra
    x = sum(row[i] << (end+i) for i in range(-end, end+5))
    alarms, column = [], []
    generated = [[None, None] for _ in pairs]
    for t in range(end+1):
        origin = end-t
        if t in pins:
            i, j = pins[t]
            index = origin+3+j
            value = x >> index & 1
            generated[i][j] = value
            x ^= (edits.get((i, j), value) ^ value) << index
        if (x >> origin) & 7 == 0:
            alarms.append(t)
        column.append(str(x >> (origin+2) & 1))
        x ^= (x >> 1) | (x >> 2)
    column = "".join(column)
    deliveries = receive(column)
    if listen(column) != tuple(alarms):
        raise AssertionError("raw and temporal alarms disagree")
    return Orbit(tuple(alarms), tuple(map(tuple, generated)), deliveries, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("--edit", nargs=3, type=int, action="append", default=[])
    parser.add_argument("--rounds", type=int, default=6)
    args = parser.parse_args()
    tape = encode(args.left, args.right)
    src = source(tape, args.rounds)
    result = replay(tape, edits={(i, j): b for i, j, b in args.edit})
    print("generated commands", src.writes)
    print("bank widths", tuple(len(w) for _, w in src.banks), "empty", src.halted)
    print("generated pins", result.generated)
    for delivery in result.deliveries:
        print(delivery)
    print("alarms", result.alarms)


if __name__ == "__main__":
    main()
