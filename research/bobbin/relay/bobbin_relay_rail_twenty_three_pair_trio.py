"""One unsigned physical command bit per 3-state Rule 30 instruction.

The ordinary orbit is unedited. The diagnostic samples a predetermined
grid including a one-cell zero report at each command. Decoding a full
unbounded integer uses an expanding grid of possible marker delays.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_write import CODE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


WIDTH = (212, 260)
TICKS = (144, 168)
NEXT = ("201", "102")
WORDS = tuple(f"{code:034b}"[::-1] for code in CODE)
SUFFIX = tuple(field("101")+WORDS[1]+field(w) for w in ("100000", "100100000"))


def record(c, b):
    return WORDS[1-int(b)]+SUFFIX[c]


def install(bits, counted=False, *, period="0"):
    """The pre-run 8 ticks align the junctions at one-site Hamming distance."""
    if not binary(period):
        raise ValueError("empty command period")
    header = f"{HEAD[0]:016b}"[::-1]
    west = "".join(record(counted, b) for b in period)
    raw = header+"".join(record(counted, b) for b in binary(bits))+west+west
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    word = f"{x % (1 << len(raw)):0{len(raw)}b}"
    return Row(word[len(west):], 1-len(raw)+len(west), word[:len(west)][::-1])


def port(counted, j):
    return 16+j*WIDTH[counted]


def pin(counted, j):
    return -port(counted, j)-17


def probe(counted, j, r=0):
    """The probe at offset r=0 is the instantaneous zero test."""
    t = j*TICKS[counted]+4+12*r
    return t, t-port(counted, j)-4, 1


@dataclass(frozen=True)
class Reading:
    state: int
    count: int
    zero: bool


def reference(bits, counted=False):
    a = i = 0
    results = [Reading(a, i, True)]
    for b in binary(bits):
        a = int(NEXT[int(b) ^ counted][a])
        i += int(counted and a != 1)
        results.append(Reading(a, i, i == 0))
    return results


def observe(row, length, counted=False, *, backend="auto", flips=()):
    """Read the raw cells. Only layout and program length specify the probes."""
    if length < 0:
        raise ValueError("negative program length")
    grid = [probe(counted, 0)]
    for j in range(1, length+1):
        for r in range((j if counted else 0)+1):
            for delta in (2, 6):
                t = j*TICKS[counted]+12*r+delta-8
                grid.append((t, t-port(counted, j)+1, 1))
            grid.append(probe(counted, j, r))
    ordered = sorted(grid)
    engine, bits = sample(row, ordered, backend, flips=flips)
    cells = dict(zip(ordered, bits, strict=True))
    reports = [Reading(0, 0, cells[grid[0]] == "1")]
    for j in range(1, length+1):
        for r in range((j if counted else 0)+1):
            if cells[probe(counted, j, r)] != "1":
                continue
            state = 0
            for delta in (2, 6):
                t = j*TICKS[counted]+12*r+delta-8
                state += int(cells[t, t-port(counted, j)+1, 1])
            reports.append(Reading(state, r, cells[probe(counted, j)] == "1"))
            break
        else:
            raise RuntimeError("no marker within the scheduled count range")
    return engine, reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--counted", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    row = install(args.bits, args.counted)
    engine, reports = observe(row, len(args.bits), args.counted, backend=args.backend)
    print("engine", engine, "period", len(row.left))
    print("command bit input_site state count raw_zero")
    for j, r in enumerate(reports[1:]):
        site = pin(args.counted, j)
        print(j, row[site], site, r.state, r.count, int(r.zero))
    if reports != reference(args.bits, args.counted):
        raise RuntimeError("orbit mismatch")


if __name__ == "__main__":
    main()
