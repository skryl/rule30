"""Two possible first arrivals and an unbounded generated Bobbin continuation."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race_dual.compass_growth_counter_race_dual import clock, closing, deadline, encode, terminal
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags, tree
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.moving_reel.bead.moving_reel_bead import nest, pop
from research.general.orbits.orbits import first, sample


def slot(j, k):
    return 2 + 12*((j+10)//12) + 6*k


def records(m, j, b):
    if min(m, j) < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative lengths and one bit")
    head = nest("3", m+2+j) + nest("3", j)
    return tags(head) + ("000010", "100000")[b] * 5 + tags(tree(j)) + "0000"


def trace(m, j, b):
    """Stop only at blank or the constant surviving FIFO of five 2s."""
    primary, secondary = [], []
    for sweep, (t, w, s) in enumerate(literal(load(records(m, j, b)), m+j+10)):
        if not w:
            return primary, secondary, t
        n = sweep - 2
        if 0 <= n <= j:
            a = len(nest("3", m+2+j-n)) + len(nest("3", j-n))
            primary.append(pop(t, w, a))
        if n >= j+2 and n <= j+2+m and primary[-1].appended == (2,):
            k = n-j-2
            a = len(nest("3", m-k))
            secondary.append(pop(t, w, a))
        if s.write == 1 and s.ones == (2,)*5:
            return primary, secondary, None
    raise AssertionError("missing source certificate")


@dataclass(frozen=True)
class Trial:
    backend: str
    primary: tuple
    secondary: tuple
    empty: int | None
    early: int
    late: int
    first: int | None
    through: int
    forced_first: int | None
    forced_next: int | None


def replay(m, j, b, backend="auto", *, edits=True):
    primary, secondary, empty = trace(m, j, b)
    x, y = slot(j, m), j+1
    early, late = deadline(y), closing(x)+26
    # The two-arm geometry is independent of b. Crop only below all cones.
    through = late+4
    row = encode(x, y, 1-b, lo=-through-2)
    tests = []
    for n, c in enumerate(primary):
        t = clock(n)
        p = 13 + 105*clock(y) - t
        tests.append(((t, p-2, 3), "10"+str(2-c.residue)))
        tests.append(((t+1, p-1, 1), str(c.residue-1)))
    tests.append(((clock(y), terminal(y), 1), str(int(bool(secondary)))))
    for k, c in enumerate(secondary):
        t = closing(slot(j, k))
        p = 13-closing(x)+t
        tests.append(((t-9, p-9, 1), str(2-c.residue)))
        tests.append(((t-8, p-8, 1), str(c.residue-1)))
        tests.append(((t, p, 1), str(c.residue-1)))
        tests.append(((t, 11, 1), str(int(k == m))))
    tests.sort()
    name, read = sample(row, [w for w, _ in tests], backend)
    if read != [s for _, s in tests]:
        raise AssertionError("source and physical reads disagree")
    hit = first(row, "0011", through, backend, site=-2)[1]
    if hit != (None if empty is None else late if secondary else early):
        raise AssertionError("wrong first hit")
    changed = twice = None
    if edits:
        flip = (clock(y), terminal(y))
        changed = first(row, "0011", through, backend, site=-2, flip=flip)[1]
        if changed != (early if secondary else (late if m % 2 == 0 else None)):
            raise AssertionError("wrong first switch")
        changes = ([] if secondary else [flip]) + [(closing(x)-1, 12)]
        twice = first(row, "0011", through, backend, site=-2, flips=changes)[1]
        if twice != (None if m % 2 == 0 else late):
            raise AssertionError("wrong second switch")
    return Trial(name, tuple(primary), tuple(secondary), empty, early, late,
                 hit, through, changed, twice)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("j", type=int)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--no-edits", action="store_true")
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    if args.source_only:
        print(trace(args.m, args.j, args.b))
    else:
        print(replay(args.m, args.j, args.b, args.backend, edits=not args.no_edits))
