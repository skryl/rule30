"""One Rule 30 input per source word. The alarm indicates actual exhaustion.

This checks a restricted eight-appendant family whose halting law is parity.
No interpreter supplies bits to the physical orbit. Row positions and times
use the length alone. Two diagnostic runs check the causal comparisons.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.loom import seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.general.trit_latch.trit_latch import PATTERN
from research.track.spool.track_spool import X, epoch

AGES = (0, 10, 60)
PINS = (
    (0, 1, 2, 3, 5, 6, 7, 90),
    (0, 90, 2, 3, 5, 7, 8, 11),
    (7, 52, 79, 91, 93, 94, 95, 99, 100, 101, 114, 88, 115, 119, 120, 121,
     128, 129, 89, 130, 131, 133, 134, 135, 139, 140, 141, 90, 148, 149, 153, 154, 155, 168, 169, 173),
)
LATE = (327, 325, 324, 323, 319, 318, 317, 315,
        314, 328, 313, 312, 311, 310, 309, 305,
        331, 304, 303, 301, 300, 299, 298, 297,
        296, 337, 295, 291, 290, 289, 287, 286)


def tickets(word):
    return "11"+"".join("1"+b for b in binary(word))


def commands(word):
    return "".join("00000201" if b == "1" else "10001010" for b in tickets(word))+"0"


def source(word):
    """Four successive configurations, beginning at the raw source."""
    trace = [("".join("0000000"+b for b in tickets(word)), 4)]
    for _ in range(3):
        trace.append(epoch(*trace[-1]))
    return tuple(trace)


def exhaustion(trace):
    """Detect permanent pair doubling, or check literal exhaustion on the other branch."""
    tape, phase = trace[-1]
    assert tape and tape == "".join(X)*(len(tape)//16)
    if phase == 4:
        assert epoch(*epoch(tape, phase)) == (tape+tape, phase)
        return None
    assert phase == 0
    n = 3
    while tape:
        tape, phase = epoch(tape, phase)
        n += 1
        if n > 10 + 2*len(trace[-1][0]).bit_length():
            raise AssertionError("zero drain took too many epochs")
    return n


def anchor(m, k):
    return 1+110*m-326*(8*k+1)


def early(m, k, e):
    return AGES[e], anchor(m, k)+AGES[e], 206


def late(m, k):
    j = 8*k+7
    return 216*j, 1+110*(m-j)-40, 52


def last_phase(m):
    return 216*(m-1), 119, 1


def pick(s, pins, keep=False):
    block = "".join(s[i] for i in pins)
    return block if keep or "1" in block else ""


def row_at(data, m, n, e):
    tape = "".join(pick(data[early(m, k, e)], PINS[e], e == 0) for k in range(n))
    phase = 4*int(data[early(m, 0, e)][186])
    return tape, phase


def stream_at(data, m, n):
    tape = "".join(pick(data[late(m, k)], [i-286 for i in LATE]) for k in range(n))
    return tape, 4*int(data[last_phase(m)])


def reroute(word, other, e=1, backend="auto"):
    """Overwrite only those eligible marks differing between the two words."""
    if len(word) != len(other) or e not in (0, 1):
        raise ValueError("expected equal lengths and epoch 0 or 1")
    program = commands(word)
    m = len(program)
    active = tickets(word)
    # Read the whole cone for these rows, including any touched controller sites.
    row = seed(program, 1)
    flips = [(AGES[e], anchor(m, k)+AGES[e]+90)
             for k, (a, b) in enumerate(zip(active, tickets(other))) if a != b]
    windows = [early(m, k, r) for r in range(e+1, 3) for k in range(len(active))]
    _, raw = sample(row, windows, backend, flips=flips)
    data = dict(zip(windows, raw))
    target = source(other)
    for r in range(e+1, 3):
        assert row_at(data, m, len(active), r) == target[r]
    return tuple(flips)


@dataclass(frozen=True)
class Report:
    backend: str
    packets: int
    trace: tuple
    empty: int | None
    gate: str
    hits: tuple
    changed: tuple


def replay(word, periods=3, backend="auto"):
    program = commands(word)
    m, n = len(program), 2*(len(word)+1)
    row = seed(program, periods)
    t = 216*m
    end = t+21+17*periods-1
    windows = [(i, -6, 8) for i in range(end+1)]
    windows.extend(early(m, k, r) for r in range(3) for k in range(n))
    windows.extend(late(m, k) for k in range(n))
    windows.append(last_phase(m))
    windows.extend((t+i, 7, 1) for i in range(3))
    windows.sort()
    name, samples = sample(row, windows, backend)
    data = dict(zip(windows, samples))
    trace = tuple(row_at(data, m, n, r) for r in range(3)) + (stream_at(data, m, n),)
    assert trace == source(word)
    empty = exhaustion(trace)
    gate = "".join(data[t+i, 7, 1] for i in range(3))
    assert gate == ("001" if empty is None else "000")
    hits = tuple(i for i in range(end+1) if data[i, -6, 8] == PATTERN)
    shifted = [(i, -6, 8) for i in range(t+2, end+1)]
    _, other = sample(row, shifted, backend, flip=(t+2, 7))
    changed = tuple(i for i, s in enumerate(other, t+2) if s == PATTERN)
    expected = tuple(t+21+17*k for k in range(periods))
    assert hits == (expected if empty is not None else ())
    assert changed == (() if empty is not None else expected)
    return Report(name, m, trace, empty, gate, hits, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--other", help="check one-cell mark replacements at epochs 0 and 1")
    parser.add_argument("--periods", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    info = replay(args.word, args.periods, args.backend)
    print(info.backend, info.packets, "packets")
    for i, (bits, p) in enumerate(info.trace):
        print("Epoch", i, "phase", p, len(bits), "raw bits")
    print("First empty epoch", info.empty, "site 7 at arrival", info.gate)
    print("First pulses", info.hits, "single change", info.changed)
    if args.other is not None:
        for j in range(2):
            print("Changed marks", reroute(args.word, args.other, j, args.backend))
