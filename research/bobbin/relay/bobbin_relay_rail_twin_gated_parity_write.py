"""Compare the actual local writes made by distinct modified counts."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_bank as bank
from research.general.orbits.orbits import sample


def limit(q):
    if q < 123:
        raise ValueError("expected a higher tap")
    return 2 + (q-117)//2 + 4


class Report(NamedTuple):
    backend: str
    tick: int
    cursor: int
    parity: int
    marker: int
    rays: tuple


def observe(row, top, budget, *, backend="auto"):
    """All samples from one unmodified Rule 30 orbit. Find the alert before alignment."""
    if top < 125:
        raise ValueError("more taps needed")
    end = 11 + limit(top-2)
    queries = [(t, t-908-top, top-19) for t in range(budget+end+1)]
    engine, data = sample(row, queries, backend)
    packet = bank.head.packet(((q[1], w) for q, w in zip(queries, data)), -951)
    if packet is None or packet[0] > budget:
        raise ValueError("no alert in the recorded segment")
    t, z, p, c, gates = packet

    def face(d):
        j = z-queries[t+d][1]
        return data[t+d][j:j+4]

    delay = next(d for d in range(6) if face(d) == "0010")
    if face(delay+2) != "0000" or face(delay+4)[:2] != "01":
        raise AssertionError("missing repair at the alert position")
    # Bit q corresponds to site time-908-q. Only retain the post-repair section.
    rays = tuple(int(x, 2) << 20 for x in data[t+10:t+end+1])
    return Report(engine, t, z, p, c, rays)


class Write(NamedTuple):
    elapsed: int
    control: int
    target: int
    auxiliary: int
    old: int
    first: int
    second: int


def contrast(x, y, m, q):
    if not m and q != 122 or m and q < 123:
        raise ValueError("wrong control")
    if m and x.tick-x.cursor != y.tick-y.cursor:
        raise AssertionError("different cursor phases")
    window = range(limit(q)+1) if m else (6, 7)
    for r in window:
        a, b = x.rays[r], y.rays[r]
        u, v = a >> q & 1, b >> q & 1
        if u == v or (m and (a ^ b) >> (q-1) & 1):
            raise AssertionError("missing physical control")
        if not m and (a >> 121 & 1, b >> 121 & 1) != (u, v):
            raise AssertionError("missing copy")
        for j, z in ((q+1, q-1), (q+2, q+1)) if m else ((123, 121),):
            if (m and (a | b) >> z & 1) or (a ^ b) >> j & 1:
                continue
            old = a >> j & 1
            new = x.rays[r+1] >> j & 1, y.rays[r+1] >> j & 1
            if new != (old ^ u, old ^ v):
                raise AssertionError("wrong update")
            return Write(r+10, q, j, z, old, u, v)
    raise AssertionError("no split from equal target")


def groups(reports, taps):
    """Group by lower count digits. The first low and polarity must be shared."""
    found = {}
    for (k, marker), report in reports.items():
        for m, q in enumerate(taps[1:], 1):
            rays = report.rays
            r = next(i for i in range(limit(q)-3) if not rays[i] >> (q-1) & 1)
            u = rays[r] >> q & 1
            if (rays[r] ^ rays[r+1]) >> (q+1) & 1 != u:
                raise AssertionError("missed first-low update")
            phase = 10+r, u ^ (k >> m & 1)
            if found.setdefault((m, k % (1 << m)), phase) != phase:
                raise AssertionError("inconsistent delay or polarity")
    return found


def trial(values, *, backend="auto"):
    taps = (122,) + bank.taps(6)[1:]
    reports = {}
    for k, c in product(values, range(2)):
        hit = observe(bank.demo(k, c, backend=backend), max(taps)+2, 17400, backend=backend)
        if (hit.parity, hit.marker) != (k % 2, c):
            raise AssertionError("wrong alert")
        reports[k, c] = hit
    stats, examples = Counter(), {}
    for (a, c), (b, d) in combinations(reports, 2):
        if a == b:
            continue
        m = ((a ^ b) & -(a ^ b)).bit_length()-1
        x, y = reports[a, c], reports[b, d]
        write = contrast(x, y, m, taps[m])
        stats[m, write.target-write.control] += 1
        examples.setdefault(m, (a, c, x.tick, b, d, y.tick, write))
    return reports, stats, examples


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all unordered unequal-count pairs")
    args = parser.parse_args()
    values = range(64) if args.full else (0, 1, 2, 4, 8, 16, 32)
    reports, stats, examples = trial(values)
    enabled = groups(reports, (122,)+bank.taps(6)[1:])
    print(len(enabled), "shared enables, elapsed", sorted({x[0] for x in enabled.values()}))
    print(sorted({x.backend for x in reports.values()}), len(reports), "unmodified orbits")
    for m in sorted(examples):
        print("digit", m, examples[m], "targets +1/+2", stats[m, 1], stats[m, 2])
    print(sum(stats.values()), "distinct-count pairs")


if __name__ == "__main__":
    main()
