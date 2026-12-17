"""A third-sweep cyclic tag mark and a stationary Rule 30 packet.

First run the unmodified cellular automaton. A separate literal cyclic
tag run checks the generated data. Either optional one-cell trial starts
from the exact unmodified input and keeps every other site intact.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom.cycle.forward_loom_cycle import EVEN, HOLD, ODD, alarm, decode
from research.forward_loom.cycle_live.forward_loom_cycle_live import supply
from research.forward_loom.probe.forward_loom_probe import packed, step, weave
from research.forward_loom.seam.forward_loom_seam import TABLE


TERMINAL = HOLD[:7]+"01100100"+"1"*35+"0100"


def script(bits):
    if set(bits) - set("01"):
        raise ValueError("expected a binary word")
    word = "01"+bits
    letters = []
    for i, c in enumerate(word):
        offset = (len(word)-i-1) % 2
        letters.append(HOLD*3 if c == "0" else ODD if offset else EVEN)
    seed = 616 if len(word) % 2 else 1130
    plan = [(int(v), 0) for b in "".join(letters)+TERMINAL for v in b+"1"]
    return seed, plan


def install(bits, size):
    seed, plan = script(bits)
    return seed, weave(plan, size, supply(size))


def cone(seed, rail, ticks, edit=None):
    if len(rail) <= ticks or ticks < 0:
        raise ValueError("invalid cone")
    x = packed(rail, seed, ticks)
    result = []
    for t in range(ticks+1):
        if edit and t == edit[0]:
            x ^= 1 << (ticks+edit[1])
        result.append((x >> ticks) & 31)
        x = step(x)
    return result


class Command(NamedTuple):
    age: int
    head: str
    packet: str


def source(bits, cycles):
    """Actual queue without a sentinel. Follow the first generated
    0001 until consumed or until an older record marks.
    """
    tape = "".join(b+"010" for b in "01"+bits)
    age = 0

    def advance():
        nonlocal tape, age
        out = TABLE[age % 4] if tape[0] == "1" else ""
        tape = tape[1:]+out
        age += 1
        return out

    for _ in range(len(tape)):
        out = advance()
        assert out != "11"
    records = []
    for b in "01"+bits:
        if b == "1":
            assert tape.startswith("0100")
            out = advance()
            assert not out
            records.append(Command(age, "01", advance()))
            if records[-1].packet == "11":
                return records, []
        else:
            records.append(Command(age+1, "", ""))
        assert tape.startswith("00")
        a, b = advance(), advance()
        assert not a and not b
    assert tape == "0001" * sum(x.packet == "0001" for x in records)
    third = []
    for _ in range(cycles+1):
        head = tape[:4]
        assert head == "0001"
        for _ in range(3):
            out = advance()
            assert not out
        third.append(Command(age, head, advance()))
        if third[-1].packet == "11":
            break
    return records, third


class Report(NamedTuple):
    writes: int
    sweep: int | None
    command: int | None
    alarm: int | None
    intervention_ticks: tuple[int, ...]


def replay(bits, cycles=5, upper=0):
    if cycles < 0 or upper < 0:
        raise ValueError("negative duration or suffix")
    t = 54*(len(bits)+2)
    ticks = t+108+18*cycles
    seed, rail = install(bits, ticks+1)
    seed |= upper << 15
    rows = cone(seed, rail, ticks)
    gap = alarm(rows)
    records, third = source(bits, cycles)
    writes = 0
    for j, record in enumerate(records):
        assert decode(rows[54*j+22]) == (record.head, record.packet)
        writes += int(record.packet == "0001")
    assert rows[76] & 15 == 8
    if not third:
        assert gap == 54*(len(records)-1)+22
        return Report(writes, 2, records[-1].age, gap, ())
    assert decode(rows[t+26])[1] == third[0].packet
    if third[0].packet == "0001":
        assert gap is None
        for j, item in enumerate(third[1:]):
            assert decode(rows[t+108+18*j+14])[1] == item.packet
        return Report(writes, None, None, None, ())
    assert gap == t+26 and rows[gap] == 26
    assert rows[t+14] & 15 == 8
    assert rows[t+22] >> 1 == 8
    for edit in ((t+14, 3), (t+22, 4)):
        trial = cone(seed, rail, ticks, edit)
        assert trial[:edit[0]] == rows[:edit[0]]
        assert trial[edit[0]] ^ rows[edit[0]] == 1 << edit[1]
        assert trial[t+22] >> 1 == 0
        assert alarm(trial) is None
        for j in range(cycles):
            assert trial[t+108+18*j+14] & 15 == 8
    return Report(writes, 3, third[0].age, gap, (t+14, t+22))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="111")
    parser.add_argument("--cycles", type=int, default=5)
    args = parser.parse_args()
    print(replay(args.word, args.cycles))
