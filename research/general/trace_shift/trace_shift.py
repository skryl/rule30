"""One seed, two neighboring receiving rays, arbitrarily many digit transfers."""

from argparse import ArgumentParser
from dataclasses import dataclass

# First four left-moving taps of the single-cell clock. Recomputed by the tests.
TAPS = (3, 8, 29, 400)


def frame(row):
    """The bit at index r+2 denotes site t+r on row t. Retain r >= -2."""
    return row ^ ((row >> 1) | (row >> 2))


def advance(row):
    """Read relative to the moving left edge for the independent tap search."""
    return (row << 2) ^ (row | (row << 1))


def find_tap(power, limit):
    """First coordinate j differing at ages jp and jp+p for p=2^power."""
    p = 1 << power
    mask = (1 << (limit+1))-1
    row = 1
    for j in range(limit+1):
        prev = row
        for _ in range(p):
            row = advance(row) & mask
        if (prev ^ row) >> j & 1:
            return j
    raise ValueError("tap beyond search limit")


@dataclass(frozen=True)
class Write:
    tick: int
    site: int
    old: int
    control: int
    data: int
    new: int

    @property
    def change(self):
        return self.old ^ self.new


def replay(k, taps=TAPS, initial=False, restore=False, flip=None):
    """The two possible initial sites are 0 (control) and 2k (source).

    In the diagnostic run only, restore ray zero at k+1 to its former
    value. Flip is a separate one-site diagnostic at an incoming digit.
    """
    if k <= 0 or not taps or any(j < 2 for j in taps):
        raise ValueError("use positive distance and a nonempty tap sequence")
    if initial + restore + (flip is not None) > 1:
        raise ValueError("choose one variant")
    events = {k+j//2: (i, j % 2) for i, j in enumerate(taps)}
    if len(events) != len(taps) or (flip is not None and flip not in range(len(taps))):
        raise ValueError("ambiguous gate or invalid change index")
    row = (1 << (2*k+2)) | (4 if initial else 0)
    result = []
    for t in range(max(events)+1):
        if t == k and restore:
            stored = row & 4
        if t == k+1 and restore:
            assert row & 4 != stored
            row ^= 4
        if t in events:
            index, s = events[t]
            if flip == index:
                row ^= 1 << (s+2)
            old, control, data = (row >> (s+r) & 1 for r in range(3))
            row = frame(row)
            new = row >> s & 1
            result.append(Write(t, t+s-1, old, control, data, new))
        else:
            row = frame(row)
    return tuple(result)


def code(writes, field):
    return "".join(str(getattr(w, field)) for w in writes)


def edge(k, ticks, seed=1):
    """Post-contact effective histories. The leftmost 1 is at zero.

    The cut is -2k-2. The two physical rays above it are -2k-1 and -2k.
    A period of silence through the preceding tick comes for free.
    """
    if k < 0 or ticks < 0 or seed <= 0 or seed % 2 != 1:
        raise ValueError("nonnegative times and a positive odd seed required")
    x = seed << (2*k+1)
    for _ in range(k):
        x = frame(x)
    out = []
    for _ in range(ticks):
        out.append((x & 1, int(bool(x & 3))))
        x = frame(x)
    return tuple(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--contact", type=int, default=3199)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    if args.table:
        for k in range(args.contact, args.contact+16):
            w = replay(k)
            print(k, "input", code(w, "data"), "output", code(w, "new"))
    else:
        for variant in ("ordinary", "initial", "restore"):
            w = replay(args.contact, initial=variant == "initial", restore=variant == "restore")
            print(variant, "changes", code(w, "change"))
            for step in w:
                print(step)
