"""Four disjoint toggles compare two independently loaded Bobbin operands.

The separated X/Y stream is a restricted source family. The detector looks
only at site 2. The binary tag interpreter runs separately, after detection.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_drift_meet.compass_queue_flare_drift_meet import contact, date
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags, tree
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

WEST = "".join(bit(37-i) for i in range(143))
EAST = "".join(bit(38+i) for i in range(143))


def stream(i, j):
    """A legal X/Y choice string. Its Bobbin tape is load(stream(i, j))."""
    if i < 0 or j < 0:
        raise ValueError("negative depth")
    return tags(tree(2*i))+"00000"+tags(tree(2*j))+"0000"


def measure(word):
    """Parse six-record groups up to the five-X spacer. No depth decoding."""
    binary(word)
    k = 0
    while 6*k+6 <= len(word):
        s = word[6*k:6*k+6]
        if s[1] == "0" and s[3] == "0":
            return k, max(0, len(word)-6*k-9)//6
        k += 1
    return k, 0


def base(k):
    return 9+286*k


def station(n):
    return 3*n+2


def left_sites(k):
    return base(k)+10, base(k)+13


def right_sites(m):
    return base(m)+11, base(m)+16


def field(k, m):
    if min(k, m) < 1:
        raise ValueError("stations must be positive")
    data = list(EAST*(2*(k+m+1)))
    for x in left_sites(k):
        data[x] = str(1-int(data[x]))
    for x in right_sites(m):
        data[x] = str(1-int(data[x]))
    return Row("".join(data), 0, WEST, EAST)


def encode(word):
    left, right = measure(word)
    return field(station(left), station(right))


@dataclass(frozen=True)
class Replay:
    backend: str
    through: int
    first: int | None
    gate: str
    late: str
    early_edit: int | None
    late_edit: int | None
    empty_command: int | None


def source(word):
    """Exact generation steps until empty or the q=4 nonempty invariant."""
    for t, tape, (write, ones) in literal(load(word), len(word)+4):
        if not tape:
            return t
        if write == 4 and ones and 3 not in ones:
            return None
    raise AssertionError("the input is outside the supported depth family")


def replay(i, j, backend="auto", *, diagnostic=False):
    word = stream(i, j)
    row = encode(word)
    a, b = measure(word)
    # Width supplies a finite experiment horizon. The infinite detector has none.
    through = date(max(a, b))+11
    used, event = first(row, "00", through, backend, site=2, vertical=True)
    p = min(a, b)
    early = 10, base(station(p))+10
    t, z = contact(p)
    _, (gate, late) = sample(row, [(*early, 1), (t, z-1, 8)], backend)
    changed = delayed = None
    if diagnostic:
        changed = first(row, "00", through, backend, site=2, vertical=True, flip=early)[1]
        delayed = first(row, "00", through, backend, site=2, vertical=True, flip=(t, z))[1]
    end = source(word)
    if end is None:
        target, inner, profile, opposite = None, "0", "00111110", date(p)
    else:
        if end >= t:
            raise AssertionError("late bit precedes source exhaustion")
        target, inner, profile, opposite = date(p), "1", "01101001", None
    if (event, gate, late) != (target, inner, profile):
        raise AssertionError((event, gate, late, end))
    if diagnostic and (changed, delayed) != (opposite, opposite):
        raise AssertionError((changed, delayed, opposite))
    return Replay(used, through, event, gate, late, changed, delayed, end)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left", type=int)
    p.add_argument("right", type=int)
    p.add_argument("--backend", default="auto")
    p.add_argument("--diagnostic", action="store_true")
    args = p.parse_args()
    print(replay(args.left, args.right, args.backend, diagnostic=args.diagnostic))
