"""Replay the Forge clock strips on ordinary Rule 30, at all ticks.

Coordinates increase with the packed bit number. The seven strips
have period 17 in the frame moving right. The detector is the same
for every word in the cyclic tag table (11, 01).
"""
from argparse import ArgumentParser
from typing import NamedTuple

PERIOD = 272
TABLE = ("11", "01")
ALARM = 1659  # sites -10..0 in spatial order 11011110011
STRIPS = (
    0x50daf152e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213deca,
    0x50daf150e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213deca,
    0xb4f7b82f3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca,
    0xb4f7b82d3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca,
    0xb4f7b82d352ca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca,
    0x50d471b9e213deca50daf152e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3deca,
    0x50d471b9e213deca50daf150e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3deca,
)


def offset(n, i):
    return -64 if n % 2 and i % 2 else 0


def load(n, i, b):
    """Select a fixed template and set the single inverted input cell."""
    return (5 if offset(n, i) else (2 if i % 2 == 0 else 0)) + int(b)


def packed(bits, lo, hi):
    """Initial row over an inclusive interval, including the periodic tails."""
    if lo > hi or any(b not in "01" for b in bits):
        raise ValueError("invalid interval or word")
    n = len(bits)
    first = (lo+244)//PERIOD
    x = 0
    for j in range((hi+244)//PERIOD, first-1, -1):
        i = -j-n
        v = load(n, i, bits[i]) if 0 <= i < n else 0
        x = (x << PERIOD) | STRIPS[v]
    return (x >> (lo+244-PERIOD*first)) & ((1 << (hi-lo+1))-1)


def commands(word, count):
    """Ordinary cyclic tag steps, independent of the clock calculation."""
    for i in range(count):
        if not word:
            break
        packet = TABLE[i % 2] if word[0] == "1" else ""
        word = word[1:]+packet
        yield packet


class Report(NamedTuple):
    tick: int
    record: int
    source_step: int


def reference(bits):
    n = len(bits)
    operations = list(commands(bits, 3*n+1))
    age = n
    for i, packet in enumerate(operations[:n]):
        if packet == "11":
            yield Report(PERIOD*(n+i)+9, i, i)
        if packet == "01" and n % 2:
            assert operations[age] == "" and operations[age+1] == "11"
            yield Report(PERIOD*(n+i)+67, i, age+1)
        age += len(packet)


def replay(bits, drop=None, direct=False):
    """Use the full dependence cone and visit every ordinary row.

    drop selects a diagnostic change in the report path. direct
    instead changes the second digit at emission and stops at the
    missed report. The direct test takes the earliest delayed record.
    """
    if any(b not in "01" for b in bits):
        raise ValueError("expected a binary word")
    n = len(bits)
    expect = list(reference(bits))
    packets = list(commands(bits, n))
    ticks = PERIOD*(2*n+1)
    edit = None
    if drop is not None:
        if not any(report.record == drop for report in expect):
            raise ValueError("this record has no report")
        late = offset(n, drop) != 0
        edit = PERIOD*drop+9
        wire = -PERIOD*n
        if direct:
            if not late or expect[0].record != drop:
                raise ValueError("need the first report on a delayed record")
            wire -= 58
            ticks = expect[0].tick
            expect = []
        else:
            if late:
                edit += 8
                wire -= 50
            expect = [r for r in expect if r.record != drop]
    elif direct:
        raise ValueError("choose a record to change")

    lo = -PERIOD*n-74-ticks
    hi = 7+ticks
    x = packed(bits, lo, hi)
    mask = (1 << (hi-lo+1))-1
    found = []

    def cell(i):
        return (x >> (i-lo)) & 1

    def read(q):
        assert cell(q+2) == cell(q+6)
        return str(cell(q))+"1" if cell(q+6) else ""

    for t in range(ticks+1):
        k, r = divmod(t, PERIOD)
        if k < n and (not direct or t <= edit):
            q = -PERIOD*n+offset(n, k)
            if r == 0:
                assert cell(q-9) == int(k % 2 == 0)
                assert cell(q-3) == 1-int(bits[k])
            if r == 7:
                assert cell(q) == int(bits[k])
            if r == 9:
                assert read(q) == packets[k]
        if t == edit:
            assert cell(wire) == int(not late or direct)
            x ^= 1 << (wire-lo)
            if not direct:
                packets[drop] = "" if late else "01"
        stable = not direct or t < edit
        if r == 9 and k <= n and stable:
            stored = [read(PERIOD*(k-n-i)+offset(n, i)) for i in range(min(n, k+1))]
            assert stored == packets[:k+1]
        if n <= k < 2*n and stable:
            i = k-n
            q = offset(n, i)
            if r == 9:
                assert read(q) == packets[i]
            if q and r == 66:
                assert (cell(-1), cell(0), cell(1)) == (int(bool(packets[i])), 0, 0)
        if (x >> (-10-lo)) & 2047 == ALARM:
            found.append(t)
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    assert found == [r.tick for r in expect], (found, expect)
    return expect


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="01010")
    parser.add_argument("--drop", type=int)
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    rows = replay(args.word, args.drop, args.direct)
    print("tick    parent    source step")
    for tick, parent, age in rows:
        print(f"{tick:5d}    {parent:6d}    {age:11d}")
    if not rows:
        print("No match in the replay.")
