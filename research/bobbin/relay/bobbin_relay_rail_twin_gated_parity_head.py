"""A local edge observer for the 51-ray receiver and two-count return."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity as program
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_return as pair
from research.general.orbits.orbits import sample


CODES = {
    "1100100": (0, 0),
    "1101011": (0, 1),
    "00100010001011": (1, 0),
    "00100010001000": (1, 1),
}


class Hit(NamedTuple):
    tick: int
    site: int
    parity: int
    marker: int
    gates: str
    delay: int


def move(word):
    """Select the next position using just the first five bits."""
    if not word.startswith("100"):
        return 0
    return 4 if word[3:5] == "01" else 2


def read(word):
    """The detector has no address, time, phase or count input."""
    for key, value in CODES.items():
        if word.startswith(key):
            return value
    return None


def packet(series, start):
    """Follow an edge in a stream of (position, raw bits) samples."""
    z = start
    for tick, (site, data) in enumerate(series):
        pos = z-site
        if not 0 <= pos <= len(data)-14:
            raise ValueError("supplied strip ended before the tracked position")
        word = data[pos:pos+14]
        if word.startswith("01"):
            raise AssertionError("lost the first incomplete pair")
        found = read(word)
        if found is not None:
            p, c = found
            shift = 10 if p else 3
            return tick, z, p, c, word[shift:shift+4]
        z += move(word)
    return None


def replay(row, start, budget, *, backend="auto"):
    """Collect a finite strip. The first code determines whether and where to stop.

    The larger observation window accommodates all admissible probe positions.
    Each live test accesses exactly 14 cells. The extra nine ticks allow
    independent verification of the subsequent autonomous switch and repair.
    """
    queries = [(t, start+t-16, 36) for t in range(budget+10)]
    name, values = sample(row, queries, backend)
    observed = packet(((q[1], w) for q, w in zip(queries, values)), start)
    if observed is None:
        raise ValueError("no edge packet in recorded segment")
    t, z, p, c, gates = observed
    if t > budget:
        raise ValueError("segment too short for the return check")

    def face(dt):
        offset = z-queries[t+dt][1]
        if not 0 <= offset <= 32:
            raise ValueError("follow-up outside recorded strip")
        return values[t+dt][offset:offset+4]

    d = next(dt for dt in range(6) if face(dt) == "0010")
    if (any(face(j).startswith("01") for j in range(d)) or
            face(d+2) != "0000" or face(d+4)[:2] != "01"):
        raise AssertionError("unexpected switch or repair")
    expected = f"{p|c}{1-(p|c)}{p^c}{p^c}"
    if gates != expected or d != (0 if p else 3 if c else 5):
        raise AssertionError((gates, d, p, c))
    return name, Hit(t, z, p, c, gates, d)


def programs(*, backend="auto"):
    for m in (0, 1):
        for h in (0, 2*m+1):
            for p, b in product(range(2), repeat=2):
                commands = program.paired(m, h, p, b)
                row = program.initial(0, commands)
                cut = 22 + 1958*len(commands)
                engine, hit = replay(row, -cut-43, 10000, backend=backend)
                if (hit.parity, hit.marker) != (p, b):
                    raise AssertionError((commands, hit))
                yield engine, hit


def registers(full=False, *, backend="auto"):
    n = int(full)
    for j in range(n+1):
        for c in range(2):
            row = pair.initial(n, n, j, c, backend=backend)
            engine, hit = replay(row, -951, 700000 if full else 11000, backend=backend)
            if (hit.parity, hit.marker) != (n-j, c):
                raise AssertionError((j, c, hit))
            yield engine, hit


def main():
    options = ArgumentParser(description=__doc__)
    options.add_argument("--full", action="store_true", help="check all four N=i=1 returns")
    args = options.parse_args()
    for label, records in (("program", programs()), ("pair", registers(args.full))):
        for engine, hit in records:
            print(engine, label, hit, flush=True)


if __name__ == "__main__":
    main()
