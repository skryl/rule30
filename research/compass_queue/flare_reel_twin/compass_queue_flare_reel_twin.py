"""Autonomous two-pair Reel with a four-column three-row local decoder."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.compass_queue.flare_reel.compass_queue_flare_reel import PROGRAM, source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


LEFT = "".join(bit(43-i) for i in range(143))
RIGHT = "".join(bit(54+i) for i in range(143))
TIMES = (2, 4, 5, 7, 11, 12, 14, 15)
HEADS = (14, 10, 13, 17, 2, 21, 7, 21)
OPENING = {
    0x07B: "0101",
    0x0B1: "1001",
    0x0D5: "1000",
    0x0F1: "0100",
    0x13B: "0101",
    0x393: "001",
    0x3B0: "0101",
    0x3C9: "000",
    0x3D5: "0",
    0x3F2: "0110",
    0x3F4: "1001",
    0x477: "0001",
    0x4FF: "0100",
    0x596: "101",
    0x6D1: "0101",
    0x747: "001",
    0x7F0: "00100",
    0x7F6: "1010",
    0x937: "01",
    0x93F: "0001",
    0xB07: "101",
    0xB13: "110",
    0xB50: "00000",
    0xB93: "1",
    0xC95: "0000",
    0xD13: "101",
    0xD53: "00",
    0xD57: "01000",
    0xF13: "00100",
    0xF4F: "100",
    0xF70: "100",
}
TAIL = {
    0x165: "0101",
    0x516: "101",
    0x116: "001",
    0x703: "01",
    0x777: "1",
    0x377: "0",
}


def install(bits):
    if len(binary(bits)) != 2:
        raise ValueError("expected two choices for the input pairs")
    na, a, nb, b = source(bits)
    return Row(b+nb+"0"+na+nb+nb+"1"+a+"1"+a, 6, LEFT, RIGHT)


def panel(row):
    """Raw windows start at site 1. Pack only sites 2, 7, 9 and 21."""
    return sum(int(row[x-1]) << i for i, x in enumerate((2, 7, 9, 21)))


def decode(x, y, z):
    """Three consecutive nibbles in time order. No contact index or input."""
    key = x | y << 4 | z << 8
    tag = key & 0x777
    if not ((y | z) & 1):
        return ""
    if tag in TAIL:
        return TAIL[tag]
    return OPENING.get(key, "")


@dataclass(frozen=True)
class Event:
    tick: int
    key: int
    phase: int
    tape: str


@dataclass(frozen=True)
class Reading:
    runner: str
    contacts: tuple[Event, ...]
    clock: str
    horizontal: int | None
    vertical: int | None


def schedule(rows, pairs):
    yield from TIMES
    for i in range(pairs+1):
        t = 17+22*i
        yield t
        if i < pairs:
            yield t+(3 if rows[t][6] == "1" else 1)


def read(rows, pairs):
    for t in schedule(rows, pairs):
        x, y, z = map(panel, rows[t-2:t+1])
        tape = decode(x, y, z)
        yield Event(t, x | y << 4 | z << 8, len(tape) % 2, tape)
        if not tape:
            break


def report(runner, rows, pairs):
    clock = "".join(r[1] for r in rows)
    horizontal = next((t for t, r in enumerate(rows) if r[:3] == "000"), None)
    return Reading(runner, tuple(read(rows, pairs)), clock, horizontal, first_end(clock, "00"))


def replay(bits, pairs=6, *, backend="auto"):
    end = 17+22*natural(pairs)
    runner, rows = sample(install(bits), [(t, 1, 21) for t in range(end+1)], backend)
    result = report(runner, rows, pairs)
    # Source transitions are independent checks performed only after the run.
    expected = list(PROGRAM.states(source(bits), 8+2*pairs))
    assert [(e.phase, e.tape) for e in result.contacts] == expected
    for j, x in enumerate(HEADS):
        assert rows[TIMES[j]][x-1] == result.contacts[j].tape[0]
    assert rows[12][20]+rows[15][20] == bits
    empty = bits == "00"
    assert result.horizontal == (16 if empty else None)
    assert result.vertical == (17 if empty else None)
    clock = (BEAT*(1+end//11))[:end+1]
    assert result.clock[:result.vertical] == clock[:result.vertical]
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--pairs", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    r = replay(**vars(parser.parse_args()))
    print(r.runner, "tick key phase tape")
    for e in r.contacts:
        print(e.tick, f"{e.key:03x}", e.phase, e.tape or "ε")
    print("first spatial 000", r.horizontal, "first vertical 00", r.vertical)
