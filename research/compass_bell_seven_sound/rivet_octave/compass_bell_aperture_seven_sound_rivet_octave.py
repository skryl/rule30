"""Every generated control matters to a fixed period-thirteen alarm."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import packed
from research.compass_bell_seven_sound.rivet_rail.compass_bell_aperture_seven_sound_rivet_rail import (
    board as rail_board, first as rail_first, location,
)
from research.compass_bell_seven_sound.rivet_tally.compass_bell_aperture_seven_sound_rivet_tally import Clock, Observation
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("0000", "1", "1", "00000001", "10000000", "00000000", "0", "00000001"))
PICKS = ((2, 3, 5, 8, 9, 11, 12, 0), (0, 5, 6, 14, 15, 17, 1), (1, 2, 3, 7, 8, 0),
         (2, 4, 5, 8, 0), (0, 2, 6, 1), (2, 3, 0), (0, 1), (0,))


def length(m):
    return 3*m+4


def start(m):
    return 8*m+16


def batch(m):
    return start(m)+8*m+2


def stop(m):
    return batch(m)+4*m


def decide_at(m):
    return 24*m+24


def first(m):
    return rail_first(8*length(m), 0)


def spacing(m):
    return 2*decide_at(m)+4


def place(m, i):
    return location(length(m), 0, m+2+i)


def target(m):
    return location(length(m), 0, length(m)-1)


def date(m, slot):
    if m < 0 or slot < 0:
        raise ValueError("negative length or slot")
    if slot < stop(m):
        return slot
    if slot <= stop(m)+1:
        return decide_at(m)-1+(slot-stop(m))
    q, r = divmod(slot-stop(m)-2, 8)
    return first(m)+13*q+r


def word(bits):
    return "".join("0000"+d+str(1-int(d))+"00" for d in binary(bits))+"0000001001000000"


def board(bits):
    """Initial control strip plus a sparse right copy for the tape views."""
    m = len(binary(bits))
    ops = ["00"]*(m+2)+[d+"0" for d in bits]+["00"]*(m+1)+["10"]
    initial = rail_board(ops, 1)
    copy = "".join("0"*(spacing(m)-1)+d for d in bits)
    return Row(initial.data+copy, initial.start, initial.left)


class Slot(NamedTuple):
    tick: int
    command: int
    tape: str
    active: bool


class Probe(NamedTuple):
    tick: int
    site: int
    bit: int
    prior: int
    flag: int
    output: str
    result: int


class Result(NamedTuple):
    clock: Observation
    slots: tuple[Slot, ...]
    probes: tuple[Probe, ...]
    singleton: int
    submitted: int


def write(get, b):
    return "" if get(b-2) else "".join(str(get(b-j)) for j in (11, 8, 6, 4))


def display(get, m, k):
    """One row per slot. No cyclic tag transitions in this reader."""
    t = date(m, k)
    if k >= stop(m)+2:
        r = (k-stop(m)-2) % 8
        if not r and not get(0):
            return "", True
        return "".join(str(get(-p)) for p in PICKS[r]), True
    if k == stop(m):
        return str(get(target(m)-1)), True
    if k == stop(m)+1:
        return str(get(target(m))), True

    origin = location(length(m), 0)+t
    z, o = str(get(origin+1)), str(get(origin))
    w = "".join(str(get(origin+spacing(m)*(i+1))) for i in range(m))

    def stock(d):
        return z*4+d+str(1-int(d))+z*2

    def fresh(d):
        return d+z*7

    def spent(d):
        return z*4 if int(d) else ""

    def bank(tap, u):
        return "".join(map(tap, u))

    if k < start(m):
        end = z*6+o+z*2+o+z*6
        i, r = divmod(k, 8)
        if i < m:
            a = fresh(o) if r >= 5 and w[i] == "1" else ""
            b = fresh(z) if r >= 6 and w[i] == "0" else ""
            return stock(w[i])[r:]+bank(stock, w[i+1:])+end+bank(fresh, w[:i])+a+b, True
        r = k-8*m
        return end[r:]+bank(fresh, w)+z*(r >= 7)+o*(r >= 10), True
    if k < batch(m):
        j = k-start(m)
        i, r = divmod(j, 8)
        if i < m:
            b = place(m, i)
            a = str(get(b-2)) if not r else w[i]
            out = "" if not r else write(get, b) if r == 1 else spent(w[i])
            return fresh(a)[r:]+bank(fresh, w[i+1:])+z+o+bank(spent, w[:i])+out, True
        return (z+o)[j-8*m:]+bank(spent, w), True
    flags = "".join(d*4 for d in w)[k-batch(m):]
    return "".join(z for d in flags if int(d))+o, bool(int(flags[0]))


def replay(initial, m, *, edit=None, through=None):
    """An edit at m flips the singleton. Edits below m flip generated controls."""
    if through is None:
        through = first(m)+32
    if m < 0 or through < decide_at(m)+8 or edit is not None and not 0 <= edit <= m:
        raise ValueError("invalid length, edit, or horizon")
    lo = -17-through
    hi = location(length(m), 0)+spacing(m)*m+through+2
    row = packed(initial, lo, hi-lo+1)
    clock = Clock()
    slots, probes = [], []
    due = 0
    command = 0
    at = -1
    if edit is not None:
        at = decide_at(m) if edit == m else start(m)+8*edit
        site = target(m) if edit == m else place(m, edit)-2

    def get(i):
        return row >> (i-lo) & 1

    for t in range(through+1):
        if t == at:
            row ^= 1 << (site-lo)
        clock.step(t, row >> (-11-lo))
        if edit is None and t == due:
            tape, active = display(get, m, len(slots))
            slots.append(Slot(t, command, tape, active))
            command += active
            due = date(m, len(slots)) if tape else -1
        if start(m) <= t <= start(m)+8*m:
            i, r = divmod(t-start(m), 8)
            if not r and i:
                b = place(m, i-1)
                probes.append(Probe(t-8, b-2, d, prior, flag, out, get(b-6)))
            if i < m and not r:
                b = place(m, i)
                d, prior = get(b-2), get(b)
            if r == 1:
                b = place(m, i)
                flag, out = get(b-2), write(get, b)
        if t == decide_at(m):
            singleton = get(target(m))
        if t == decide_at(m)+8:
            submitted = get(target(m)-6)
        row = (row << 1) ^ (row | (row >> 1))
    return Result(clock.result(), tuple(slots), tuple(probes), singleton, submitted)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    bits = args.bits
    out = replay(board(bits), len(bits), edit=args.edit)
    print("input", word(bits))
    if args.show:
        for slot in out.slots:
            print(slot)
    for p in out.probes:
        print(p)
    print("singleton", out.singleton, "submitted", out.submitted)
    print("first 0010", out.clock.horizontal, "first 00100", out.clock.vertical)


if __name__ == "__main__":
    main()
