"""A stationary zero report from a three-bit Rule 30 countdown."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
from typing import NamedTuple

from research.penta_toll_swift.wake_adder.penta_toll_swift_wake_adder import packed


J = 842463
D = 16847632
BASE = 17690097
WORD = "10010001101001011101111"
PORTS = tuple(-41-5*k for k in range(8))
MASK = (1 << 20)-1


class Replay(NamedTuple):
    states: str
    borrows: str
    flags: str
    marked: tuple
    first: int
    edit: tuple


def signal(plate):
    """The only detector. Its string covers fixed physical sites −98 through 1."""
    return any(plate[i+76:i+99] == WORD and plate[i+140] == "1" for i in PORTS)


def back(a, b):
    """Recover the preceding column of a settled circular pair."""
    return ((b >> 1) | ((b & 1) << 19)) ^ (a | b)


def bit(word, t):
    return (word >> (t % 20)) & 1


def certificate():
    """Independently walk all columns in order, including the western overlap."""
    scale = ((1 << (20*23))-1)//MASK
    reject = sum(MASK << (20*i) for i, v in enumerate(WORD[::-1]) if v == "0")
    upper = lower = partial = 0
    a, b = 107781, 0
    matches = []
    for d in range(J+21):
        j = J-2-d
        if j >= 114:
            if not a:
                raise RuntimeError("lost a mandatory reset")
            if not d % 5044:
                upper |= a << (20*(d//5044))
                lower |= b << (20*(d//5044))
        if j == 113 and (a, b) != (0, 1006632):
            raise RuntimeError("the propagation missed its initial pair")
        if j == 91 and a != 63550:
            raise RuntimeError("incorrect low digit")
        partial = ((partial << 20) | MASK) & (a*scale ^ reject)
        if partial >> 440:
            matches.append((j+22, partial >> 440))
        a, b = back(a, b), a
    if matches != [(842424, 128)]:
        raise RuntimeError("the marker failed uniqueness at phase seven")
    return upper, lower


@lru_cache(maxsize=1)
def west():
    """Settled columns around the detector, beginning at J−110."""
    a, b = 107781, 0
    columns = []
    for _ in range(109):
        columns.append(a)
        a, b = back(a, b), a
    return tuple(reversed(columns))


def lower(b, c):
    """Directly settle both literal digits through ray 114, in canonical time."""
    delay = 610+5*(b+2*c)
    rows = packed(b, c, 0, delay+40)
    start = rows[delay:delay+20]
    if [x & ((1 << 115)-1) for x in start] != [
            x & ((1 << 115)-1) for x in rows[delay+20:delay+40]]:
        raise RuntimeError("lower prefix did not repeat")

    def column(j):
        return sum(((x >> j) & 1) << t for t, x in enumerate(start))
    if (column(91), column(113), column(114)) != (63550, 0, 1006632):
        raise RuntimeError("incorrect canonical phase")
    return column(91), column(114)


def strip(e, change=False, initial=0):
    """Continue the six gate cells and the 35 cells beyond them by Rule 30."""
    if e not in (0, 1) or not 0 <= initial < (1 << 38):
        raise ValueError("invalid upper phase or eastern tail")
    columns = west()
    data = bit(columns[-1], 0) | ((1-e) << 2) | (initial << 3)
    edit = 42+20*(1-e)
    rows = []
    for t in range(200):
        if change and t == edit:
            if not data & 1:
                raise RuntimeError("missing borrow")
            data ^= 1
        rows.append(data)
        left = bit(columns[-3], t) | (bit(columns[-2], t) << 1)
        x = (data << 2) | left
        data = (x ^ ((x >> 1) | (x >> 2))) & ((1 << 41)-1)
    return rows


def replay(n, b, c, e, *, change=False, initial=0):
    """Check either free phase. The optional direct run identifies the actual one."""
    if n < 0 or b not in (0, 1) or c not in (0, 1):
        raise ValueError("choose a nonnegative delay and two literal bits")
    low, mid = lower(b, c)
    q = b+2*c
    rows = strip(e, change, initial)
    # Period 40 follows from the forced prefix and the two upper phases.
    start = 120+(7-5*q) % 40

    def cell(t, j):
        if j < J-2:
            return bit(west()[j-(J-110)], t)
        return (rows[t] >> (j-(J-2))) & 1

    states, flags, borrows = [], [], []
    marks, reports = [], []
    for r in range(36):
        t = start+r
        plate = ''.join(str(cell(t, J+2+r+i)) for i in range(-98, 2))
        for i in PORTS:
            if plate[i+76:i+99] == WORD:
                marks.append((r, i))
        if signal(plate):
            reports.append(r)
        if not r % 5:
            state = bit(low, t-1)+2*bit(mid, t-1)+4*cell(t-1, J+2)
            states.append(state)
            flags.append(cell(t, J+3))
            borrows.append(cell(t-5, J-2))
    if marks != [(5*k, PORTS[k]) for k in (q, q+4)]:
        raise RuntimeError("wrong marker phase")
    begin = q+4*(e ^ int(change))
    for k, state in enumerate(states):
        if state != (begin-k) % 8 or flags[k] != (state == 0) or borrows[k] != (state % 4 == 0):
            raise RuntimeError("incorrect countdown or raw flag")
    if reports != [5*begin]:
        raise RuntimeError("wrong first report")
    tick = 610+5*q+16847002+20*(1-e)
    edit = (tick, D+40*n+J-2-tick) if change else ()

    def digits(values):
        return ''.join(map(str, values))
    return Replay(digits(states), digits(borrows), digits(flags), tuple(marks),
                  BASE+40*n+reports[0], edit)


def direct(output):
    """Compare all four independent C++ orbits against the two possible phases."""
    observed = {}
    for line in output.splitlines():
        key, phase, ordinary, changed, tick, states, borrows, flags = line.split()
        b, c = map(int, key)
        e = int(phase)
        raw = replay(0, b, c, e)
        test = replay(0, b, c, e, change=True)
        if (int(ordinary), int(changed), int(tick), states, borrows, flags) != (
                raw.first, test.first, test.edit[0], raw.states, raw.borrows, raw.flags):
            raise RuntimeError(f"direct orbit disagrees at input {key}")
        if (b, c) in observed:
            raise ValueError("duplicate input")
        observed[b, c] = e
    if len(observed) != 4:
        raise ValueError("expected all four inputs")
    return observed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--change", action="store_true", help="suppress the first settled 4 to 3 borrow")
    parser.add_argument("--check", action="store_true", help="walk all columns and check marker uniqueness")
    parser.add_argument("--hex", action="store_true", help="regenerate the two packed Lean constants")
    parser.add_argument("--from-run", type=Path, help="use measured upper phases from verify.cpp")
    args = parser.parse_args()
    try:
        if args.check or args.hex:
            words = certificate()
            print("Checked 842348 resets and a unique marker at ray 842424, phase 7")
            if args.hex:
                print(*map(hex, words), sep="\n")
        observed = direct(args.from_run.read_text()) if args.from_run else None
        print("Measured input phases" if observed else "Both possible upper phases for each input")
        print("BC  E  Eight states  Borrows   Zero flag  First report")
        for c, b, e in product(range(2), repeat=3):
            if observed and observed[b, c] != e:
                continue
            run = replay(args.delay, b, c, e, change=args.change)
            print(f"{b}{c}  {e}  {run.states}      {run.borrows}  {run.flags}   {run.first}")
            if args.change:
                print("  Isolated diagnostic at (tick, site)", run.edit)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
