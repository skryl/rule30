"""A generated one authorizes a second physical write and two alarms.

The unaltered runs differ only at site 76. Separate diagnostics toggle
the first generated high or its child at the instant of writing.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, MARKER, PAD, PLATE
from research.compass.tally.compass_tally import evolve
from research.coupler.copy.coupler_copy import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row

SEED = 0x23F73DC5BA1
PROGRAM = Program(("10",))
SITE = 266
WORD = "011101101101"
END = 3168
CONTACTS = ((136, 202), (664, 726), (2872, 2930))
TAPS = (35, 34, 24, 22, 20, 19, 16, 13, 12, 8, 6, 3, 2)


def age(k, w):
    return (5+2*body(w)) << k


def states(b, count):
    """External moving-reader launch dates for comparison."""
    return tuple((8*(age(k, w)-age(0, str(b))), w)
                 for k, (_, w) in enumerate(PROGRAM.states(str(b), count)))


def board(b):
    if b not in (0, 1):
        raise ValueError("expected one input bit")
    fuel = SEED ^ ((1-b) << 34)
    return Row(f"{MARKER | PAD << 32 | fuel << 42:084b}"[::-1], 0, LEFT)


def calibrate():
    actual = tuple((SEED ^ evolve(SEED, 8 << j)).bit_length()-1 for j in range(14))
    if actual != TAPS+(-1,):
        raise AssertionError(("tap geometry", actual))
    if (evolve(SEED, 136) ^ evolve(SEED, 104)) != (1 << 24) | 1:
        raise AssertionError("wrong generated branch")
    if SEED >> 41 != 1 or evolve(SEED, 8) >> 41 != 1:
        raise AssertionError("program table")
    return actual


@dataclass(frozen=True)
class Evidence:
    input: int
    edits: tuple
    writes: tuple
    first_wire: str
    second_wire: str
    alarms: tuple
    backend: str


def replay(b, p=0, q=0, *, backend="auto"):
    """Observe the twelve-cell station and selected moving coordinates."""
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected binary diagnostic switches")
    x = board(b)
    changes = tuple(c for active, c in zip((p, q), CONTACTS) if active)
    tests = [(t, SITE, len(WORD)) for t in range(END+137)]
    taps = [(t, site, 1) for t, site in CONTACTS]
    pins = [(136, 200, 1), (136, 198, 1), (136, 197, 1),
            (664, 728, 1), (664, 725, 1), (760, 822, 1)]
    # At a genuine alternative launch retain every ray down to the
    # residual discrepancy at 42. Higher cells are all blank.
    branch = [(t, t+42, 42) for t in (136, 184, 280)] if b and p else []
    probes = sorted(tests+taps+pins+branch)
    mode, values = sample(x, probes, backend, flips=changes)
    read = dict(zip(probes, values, strict=True))

    def bit(t, i, _):
        return int(read[t, i, 1]) ^ ((t, i) in changes)

    writes = tuple(bit(*r) for r in taps)
    if writes != (b ^ p, b ^ p ^ q, int(p == q) if b else p & q):
        raise AssertionError(("generation", writes))
    first = str(writes[0])+read[pins[0]]
    second = read[pins[3]]+str(writes[1])+read[pins[4]]
    if b and (first != ("00" if p else "10") or
              second != ("010" if writes[1] else "000")):
        raise AssertionError(("raw generation", first, second))
    if b and not p and not q and (read[pins[1]]+read[pins[2]], read[pins[5]]) != ("01", "1"):
        raise AssertionError("new 10 should replace raw 01 and return a high head")
    for k, (w, r) in enumerate(zip(("00", "0", ""), branch), 1):
        t, _, _ = r
        elapsed = age(k, w)-9
        raw = int(read[r][::-1], 2) ^ ((1 << 24) if t == 136 else 0)
        if t != 8*(elapsed+4) or raw ^ evolve(SEED, 8*elapsed) != 1:
            raise AssertionError(("gap", k, t, w))

    alarms = tuple(t for t, j, width in tests if read[t, j, width] == WORD)
    expected = tuple(t for t, hi in zip((444, 2627), writes) if b and hi)
    if alarms != expected:
        raise AssertionError(("detector", alarms, expected))
    for t in range(END, END+137):
        plate = "".join(str(PLATE >> ((j-25*t) % 137) & 1) for j in range(SITE, SITE+len(WORD)))
        if read[t, SITE, len(WORD)] != plate or plate == WORD:
            raise AssertionError(("steering tail", t))
    return Evidence(b, changes, writes, first, second, alarms, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("Tap offsets from 42", calibrate())
    print("Logical launches", states(1, 5))
    for flags in product((0, 1), repeat=3):
        print(replay(*flags, backend=args.backend))
