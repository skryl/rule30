"""One raw choice, one optional packet and a stationary alarm.

Both the ordinary rows and the single-site diagnostics are raw
Rule 30 evolutions. The source simulator is a separate check.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.cycle.forward_loom_cycle import HOLD, alarm, decode
from research.forward_loom.cycle_live.forward_loom_cycle_live import supply
from research.forward_loom.harvest.forward_loom_harvest import cone, script as harvest, source
from research.forward_loom.probe.forward_loom_probe import weave


def script(b, bits):
    if b not in (0, 1):
        raise ValueError("expected one binary choice")
    before = "101110100101110111011"+str(int(b))+"1101101111011110"
    even = "0111010001110100"+HOLD*3
    odd = "0111010010100111101110100"+HOLD*2
    lead = before+(odd if len(bits) % 2 else even)
    _, plan = harvest(bits)
    return [(int(c), 0) for v in lead for c in v+"1"]+plan[108:]


def install(b, bits, size):
    return weave(script(b, bits), size, supply(size))


class Report(NamedTuple):
    packet: str
    writes: int
    command: int | None
    alarm: int | None
    altered_alarm: int | None


def read(rows, b, bits, cycles):
    records, third = source(str(int(b))+bits, cycles)
    assert rows[76] & 15 == 8*b
    assert records[2].packet == ("0001" if b else "")
    for i, item in enumerate(records[3:]):
        assert decode(rows[162+54*i+22]) == (item.head, item.packet)
    t = 162+54*len(bits)
    gap = alarm(rows)
    mark = None
    if not third:
        assert gap == 54*(len(records)-1)+22
        mark = records[-1].age
    elif third[0].packet == "11":
        assert gap == t+26
        assert rows[t+14] & 15 == rows[t+22] >> 1 == 8
        mark = third[0].age
    else:
        assert gap is None
        assert rows[t+26] & 15 == 8
        for i in range(cycles):
            assert rows[t+108+18*i+14] & 15 == 8
    return mark, gap, sum(item.packet == "0001" for item in records)


def replay(b, bits, cycles=3):
    if cycles < 0:
        raise ValueError("negative cycle count")
    ticks = 54*(len(bits)+5)+18*cycles
    rail = install(b, bits, ticks+1)
    rows = cone(1130, rail, ticks)
    assert rows[16] & 15 == 8
    assert rows[42] & 7 == b
    assert (rows[43] >> 1) & 1 == b
    mark, gap, writes = read(rows, b, bits, cycles)
    a = cone(1130, rail, ticks, (43, 1))
    u = cone(1130, rail, ticks, (76, 3))
    assert a[:43] == rows[:43] and a[43] ^ rows[43] == 2
    assert u[:76] == rows[:76] and u[76] ^ rows[76] == 8
    assert read(a, 1-b, bits, cycles) == read(u, 1-b, bits, cycles)
    return Report("0001" if b else "0000", writes, mark, gap, alarm(u))


def wait_pair(k, cycles=3):
    """The productive pair and the one-packet source of the high row."""
    if k < 0 or cycles < 0:
        raise ValueError("negative count")
    word = "00"*k
    quiet, loud = (replay(b, word, cycles) for b in (0, 1))
    t = 162+108*k
    ticks = t+108+18*cycles
    assert quiet == Report("0000", 1, None, None, t+26)
    assert loud == Report("0001", 2, 12*k+25, t+26, None)
    records, third = source(word, cycles)
    assert sum(r.packet == "0001" for r in records) == 1
    assert records[1].age == 8*k+11
    assert third[0].age == 12*k+17 and third[0].packet == "11"
    rails = [install(b, word, ticks+1) for b in (0, 1)]
    rows = [cone(1130, rail, ticks) for rail in rails]
    assert rows[0][43] ^ rows[1][43] == 2
    for b, rail in enumerate(rails):
        for flip in (0, 1):
            r = cone(1130, rail, ticks, (76, 3)) if flip else rows[b]
            value = b ^ flip
            assert r[t+22] >> 4 == value
            for j in range(2*k):
                i = 162+54*j
                assert (r[i] >> 2) & 1 == 1-value
                assert r[i+12] >> 1 == value*8
                assert (r[i+15] >> 1) & 1 == 1-value
    for edit in ((t+14, 3), (t+22, 4)):
        r = cone(1130, rails[1], ticks, edit)
        assert r[t+22] >> 1 == 0
        assert alarm(r) is None
    return quiet, loud, third[0].age


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="?", type=int, default=2)
    args = parser.parse_args()
    quiet, loud, age = wait_pair(args.pairs)
    print("Low choice", quiet)
    print("High choice", loud)
    print("Single-packet interpretation marks at command", age)
