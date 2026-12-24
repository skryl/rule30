"""Replay raw controls, target writes and lower-word sensitivity in the westward wake."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake as wake
from research.general.orbits.orbits import sample


class Run(NamedTuple):
    backend: str
    visit: int
    taps: tuple
    phase: int
    truth: str
    rounds: tuple


def audit(rows, levels):
    """Check the first mismatches over complete windows, then every physical XOR."""
    taps = []
    for m in range(levels):
        p = wake.clock(m)
        d = next((i for i, (a, b) in enumerate(zip(rows[0], rows[p])) if a != b), None)
        if d is None or d < 2:
            raise ValueError("widen the replay interval")
        if taps and d <= taps[-1]:
            raise AssertionError("unordered tap addresses")
        taps.append(d)
        for u, v in zip(rows, rows[1:]):
            if u[d-1] != "0" or int(v[d]) != int(u[d-2]) ^ int(u[d]):
                raise AssertionError("missing write")
        if any(u[d] == v[d] for u, v in zip(rows, rows[p:])):
            raise AssertionError("broken period")
    return tuple(taps)


def controlled(rows, taps):
    """Find the common phase, the complete raw control table and the four visits."""
    n = len(taps)-1
    p, d = wake.clock(n), taps[n]
    def words(s):
        return sum(int(rows[s][j]) << i for i, j in enumerate(taps[:-1]))
    tables = []
    for phase in range(4):
        table = {}
        for s in range(phase, phase+p, 4):
            w = words(s)
            c, b = int(rows[s][d-2]), int(rows[s][d])
            if w in table or words(s+p) != w:
                raise AssertionError("lower words do not cycle")
            if rows[s+p][d] == str(b) or rows[s+p][d-2] != str(c):
                raise AssertionError("control changed with target")
            table[w] = c
        if sum(table.values()) % 2:
            for i in range(n):
                if all(c == table[w ^ (1 << i)] for w, c in table.items()):
                    raise AssertionError("ignored coordinate")
            tables.append((phase, "".join(str(table[k]) for k in range(1 << n))))
    if not tables:
        raise AssertionError("no odd control table")
    q = p//2
    for s in range(p):
        seq = tuple((rows[s+i*q][taps[-2]], rows[s+i*q][d-2], rows[s+i*q][d]) for i in range(4))
        (a, b, c), (j, k, l), (r, u, v), (x, y, z) = seq
        if (a != j and b != k and c == l and
                a == r and b == u and c != v and
                j == x and k == y and l != z):
            return (*tables[0], (s, *("".join(w) for w in seq)))
    raise AssertionError("missing four-visit gate")


def verify(base, index, program, guard=0, *, levels=2, span=144, backend="auto"):
    if levels < 2 or span < 2:
        raise ValueError("at least two levels and two lanes required")
    row = wake.wave.launch(base, index, guard, program, backend=backend)
    release = wake.wave.date(base)
    o, start = 2*release-908, release+len(program)
    p = wake.clock(levels-1)
    t = start+p*span
    # A single ordinary light cone. Raw rows include every intermediate
    # lane so the search has no hard-coded candidate tap addresses.
    windows = [(start, o-start+1, 1)]
    windows += [(s, o-s, span+1) for s in range(t, t+3*p+1)]
    used, raw = sample(row, windows, backend=backend)
    if int(raw[0]) == wake.wave.band(start, 27):
        raise ValueError("the output follows the background")
    taps = audit(raw[1:], levels)
    return Run(used, t, taps, *controlled(raw[1:], taps))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all compact examples with both guards")
    parser.add_argument("--deep", action="store_true", help="one 3.4-million-tick light cone")
    args = parser.parse_args()
    if args.deep:
        print(verify(*wake.EXAMPLES[0], levels=3, span=214256))
        return
    for base, index, program in (wake.EXAMPLES if args.full else wake.EXAMPLES[:1]):
        for guard in range(2 if args.full else 1):
            print(base, index, guard, verify(base, index, program, guard), flush=True)


if __name__ == "__main__":
    main()
