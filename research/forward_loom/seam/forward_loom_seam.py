"""Seam. A fixed site misses its beat when a generated 01 issues 11.

Only raw bits are passed to the western strip installer. The cyclic tag
simulation below is an independent check, with no access to later rows.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.watch.program.watch_program import WALL, STABLE, patch, plan

TABLE = ("01", "11", "00", "0001")


def commands(bits):
    if set(bits) - {"0", "1"}:
        raise ValueError("expected a binary string")
    return tuple(c for b in bits + "1"
                 for c in ((7, 3, 3, 3) if b == "1" else (3,) * 5))


def packed(bits, lo, hi):
    """Inclusive interval of the row, with increasing sites at higher bits."""
    if lo > hi:
        raise ValueError("reversed interval")
    rail = patch(commands(bits))
    assert len(rail) == 310*(len(bits)+1)
    x = 0
    for i in range(hi, lo-1, -1):
        if i >= 1:
            bit = (106 >> (i-1)) & 1
        else:
            bit = rail[-i] if -i < len(rail) else WALL[-i % 155]
        x = 2*x + bit
    return x


def step(x):
    return (x << 1) ^ (x | (x >> 1))


class Slot(NamedTuple):
    i: int
    age: int
    phase: int
    incoming: str
    emitted: str


class Report(NamedTuple):
    slots: tuple[Slot, ...]
    first_mark: int | None
    first_alarm: int | None
    first_miss: int | None
    copies: int


def source(bits, cycles=0):
    """Literal cyclic tag execution, with command zero at the first raw bit."""
    tape = "".join(b+"010" for b in bits) + "1000"
    age = 0

    def advance():
        nonlocal age, tape
        out = TABLE[age % 4] if tape[0] == "1" else ""
        tape = tape[1:] + out
        age += 1
        return out

    records = []
    for _ in range(len(bits)+1):
        opt, a, pad, c = [advance() for _ in range(4)]
        assert not a and not c and opt in ("", "01") and pad in ("", "00")
        records.append((opt, pad))
    slots = []
    for i, (opt, pad) in enumerate(records):
        s, phase, emitted = age, age % 4, ""
        assert tape.startswith(opt+pad)
        if opt:
            first = advance()
            assert first == ""
            emitted = advance()
            assert emitted in ("11", "0001")
        slots.append(Slot(i, s, phase, opt, emitted))
        if emitted == "11":
            return tuple(slots), age-1, 0
        if pad:
            issued = [advance(), advance()]
            assert issued == ["", ""]
    copies = len(tape)//4
    assert copies and tape == "0001"*copies and age % 4 == 0
    for _ in range(cycles):
        issued = [advance() for _ in range(4)]
        assert issued == ["", "", "", "0001"]
        assert tape == "0001"*copies
    return tuple(slots), None, copies


def cone(bits, ticks, edit=None):
    """Return x[-1..] on the shrinking dependency cone of sites -1..13."""
    a = ticks + 1
    top = ticks + 13
    x = packed(bits, -a, top)
    mask = (1 << (top+a+1))-1
    if edit is not None:
        i = edit
        if not 0 <= i < len(bits):
            raise ValueError("edit must refer to a free frame")
        revised = bits[:i] + str(1-int(bits[i])) + bits[i+1:]
        y = packed(revised, -a, top)
    for t in range(ticks+1):
        if edit is not None:
            if t == 20*i+5:
                x ^= 1 << (a+1)
            if t >= 20*i+5:
                assert (x ^ y) & mask == 0
            y = step(y)
        yield (x & mask) >> (a-1)
        x = step(x)
        mask = (mask << 1) & (mask >> 1)


def replay(bits, cycles=5, edit=None):
    if cycles < 0:
        raise ValueError("negative cycle count")
    script = plan(commands(bits))
    total = len(script)
    slots, mark, copies = source(bits, cycles)
    rows = list(cone(bits, total+10*cycles+1))
    if edit is not None:
        if not 0 <= edit < len(bits) or edit >= len(slots):
            raise ValueError("unreached or fixed frame")
        changed = bits[:edit] + str(1-int(bits[edit])) + bits[edit+1:]
        revised = list(cone(bits, total+10*cycles+1, edit))
        assert rows[:20*edit+5] == revised[:20*edit+5]
        assert rows[20*edit+5] ^ revised[20*edit+5] == 4
        rows = revised
        slots, mark, copies = source(changed, cycles)

    col = [(r >> 1) & 1 for r in rows]
    alarm = next((t for t, x in enumerate(rows) if (x >> 1) & 3 == 2), None)
    miss = next((t for t in range(1, len(rows), 2) if col[t] == 0), None)
    gap = next((t for t in range(len(rows)-1) if col[t:t+2] == [0, 0]), None)
    assert gap == alarm
    if mark is not None:
        assert alarm == 20*(slots[-1].i+1) and miss == alarm+1
        assert (rows[alarm] >> 4) & 3 == 3
    else:
        assert alarm is None and miss is None
        for k in range(cycles+1):
            x = rows[total+10*k] >> 1
            assert (x >> 1) & 8191 in STABLE and x & 15 == 8
    stop = alarm if alarm is not None else len(rows)-1
    for t in range(stop+1):
        expected = script[t] if t < total else (958 >> ((t-total) % 10)) & 1
        assert col[t] == expected

    for s in slots:
        t = 20*s.i+4
        b = int(bool(s.incoming))
        old = int(bits[s.i]) if s.i == edit else b
        q = s.phase//2
        assert rows[t-1] & 3 == 3-old
        assert (rows[t] >> 1) & 7 == old + 4*q
        assert (rows[t+1] >> 2) & 1 == (b ^ q)
        x = rows[t+16] >> 1
        if not s.incoming:
            assert x & 7 == 4*q
        elif s.emitted == "0001":
            assert x & 15 == 8
        else:
            assert (x >> 3) & 3 == 3 and x & 3 == 2
    return Report(slots, mark, alarm, miss, copies)


def remove_high(bits, k):
    """One-cell negative control for a live cycle, including the full cone."""
    if k < 0 or source(bits)[1] is not None:
        raise ValueError("requires a reachable live cycle")
    t = 20*(len(bits)+1) + 10*k
    a = t+10
    x = packed(bits, -a, a+3)
    for _ in range(t):
        x = step(x)
    assert (x >> a) & 15 == 8
    y = x ^ (1 << (a+3))
    for _ in range(10):
        assert (y >> a) & 3 != 2
        x, y = step(x), step(y)
    return (x >> a) & 15, (y >> a) & 15


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits")
    p.add_argument("--cycles", type=int, default=5)
    p.add_argument("--edit", type=int, help="flip site 1 one tick after this frame input")
    args = p.parse_args()
    r = replay(args.bits, args.cycles, args.edit)
    for s in r.slots:
        print(s)
    if r.first_alarm is None:
        print(f"live with {r.copies} circulating copies, checked {args.cycles} cycles")
    else:
        print(f"first 11 at command {r.first_mark}, 01 at tick {r.first_alarm}, "
              f"missed beat at tick {r.first_miss}")


if __name__ == "__main__":
    main()
