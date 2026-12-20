"""Read an unbounded pulse count and a writable three-cell counter on one orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(start=0):
    """Both exterior words are fixed. The two joins differ only at site -29."""
    if start not in (0, 1):
        raise ValueError("expected a bit")
    left = "".join((f"{0x3e28:014b}" if b == "0" else f"{0xf8ba8:020b}")[::-1]
                   for b in "0100100000")
    return Row(f"{0xf47831463 | (start << 29):036b}", -35, left, f"{0xf8ba8:020b}")


@dataclass(frozen=True)
class Visit:
    index: int
    control: int
    marker: int
    small: int
    count: int
    terminal: int


def _read(words):
    trits = "".join(str(min(2, int(word, 2))) for word in words)
    n = 0
    while trits.startswith(Q, n*len(Q)):
        n += 1
    for b, marker in enumerate(TRACES):
        if trits.startswith(marker, n*len(Q)):
            return n, b
    raise RuntimeError("expected a complete train and marker")


def replay(through=16, *, edit=None, backend="auto"):
    """Return visits zero through the requested index, inclusive.

    edit=(j,k) replaces the high two bits after reading the counter at visit
    j. The requested k must have the same low bit as j. Restrict observation
    to the proved window where the full outer history remains independent.
    """
    if through < 0:
        raise ValueError("expected a nonnegative final visit")
    flips = []
    if edit is not None:
        j, k = edit
        if not 1 <= j <= through <= 3*j or not 0 <= k < 8 or (k ^ j) & 1:
            raise ValueError("choose 1 <= j <= through <= 3*j and k in 0..7 matching j's parity")
        t = 96*j+31
        flips = [(t, t-35-i) for i in (1, 2) if (j ^ k) >> i & 1]
    windows = []
    for j in range(through+1):
        t = 96*j
        windows.extend(((t, t-29, 1), (t+31, t+31-37, 3)))
        windows.extend((u, u-35, 2) for u in range(t, t+12))
        windows.extend((u, u-35-152*j, 2) for u in range(t, t+12*j+12))
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, values = sample(install(), [windows[i] for i in order], backend, flips=flips)
    raw = [""]*len(order)
    for i, value in zip(order, values):
        raw[i] = value
    it = iter(raw)
    visits = []
    for j in range(through+1):
        control = int(next(it))
        small = int(next(it), 2)
        _, marker = _read([next(it) for _ in range(12)])
        count, terminal = _read([next(it) for _ in range(12*j+12)])
        visits.append(Visit(j, control, marker, small, count, terminal))
    return engine, visits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=16)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("VISIT", "VALUE"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, visits = replay(args.through, edit=args.edit, backend=args.backend)
    print("runner", engine)
    print("visit  tick  raw  marker  counter at +31  outer train")
    for v in visits:
        change = f"   write {args.edit[1]:03b}" if args.edit and v.index == args.edit[0] else ""
        print(f"{v.index:5} {96*v.index:5}    {v.control}     M{v.marker}             {v.small:03b}"
              f"  Q^{v.count} M{v.terminal}{change}")


if __name__ == "__main__":
    main()
