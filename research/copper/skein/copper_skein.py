"""Read a generated pair on a Switch register and flip its first bit on a copy."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.lace.bobbin_lace import code, load, verify
from research.copper.weft.copper_weft import approach, interleave, positions, pull
from research.copper.weft_pulse.copper_weft_pulse import onset
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom.switch.forward_loom_switch import KEY, PROFILE, build, invert, plate
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row


def command(read, a):
    if read:
        return (0, 1, 2) if a == "1" else (2, 0, 2)
    return (0, 2, 2) if a == "1" else (1, 2, 2)


@lru_cache(maxsize=16)
def sector(p, width, read, a):
    n = width-468
    raw = plate(124-n, n)
    for op in reversed(build([command(read, a)])):
        key = KEY[op]
        raw = invert(raw, 78)+plate(124-117, 117-len(key))+key
    return pull(raw, 78*p)


def field(left, right, stationary=False):
    data = interleave(left, right)
    p = list(positions(len(data)))
    n = p[-1]
    stop = (2535 if stationary else 117)*n
    strips = []
    for j, a in enumerate(data):
        r = p[j+1]-4
        edge = 117*(p[j+2]-4) if j+1 < len(data) else stop
        strips.append(sector(r, edge-117*r, j % 2, a))
    raw = (approach(n) if stationary else "")+"".join(reversed(strips))
    return Row(raw+bits(PROFILE[0][0], 10), 8+2717*n-len(raw))


def source(left, right, k):
    """Literal queue replay up to the two tested third-turn writes."""
    w = deque(load(left, right))
    records = code(left, right)
    earlier = records[:20*k]
    rank = 10*len(records)+1+len(earlier)+4*earlier.count("1")+2
    observed = []
    for j in range(rank+2):
        a = w.popleft()
        word = TABLE[j % 5] if a == "1" else ""
        if j >= rank:
            observed.append((a, word))
        w.extend(word)
    return rank, *observed


@dataclass(frozen=True)
class Replay:
    backend: str
    rank: int
    before: str
    after: str
    append: str
    agreement: str
    first: int | None


def replay(left, right, k=0, backend="auto", *, edit=False, stationary=False):
    data = interleave(left, right)
    if k < 0 or k >= len(left) or left[:k] != right[:k]:
        raise ValueError("choose an existing pair after an agreeing prefix")
    p = list(positions(len(data)))
    row = field(left, right, stationary)
    n = p[-1]
    u, v = p[2*k+1:2*k+3]
    pin = 78*u, 12+2717*n-39*u
    windows = [(*pin, 1), (78*v, 12+2717*n-39*v, 3)]
    flip = pin if edit else None
    used, (bit, values) = sample(row, windows, backend, flip=flip)
    # sample returns the pre-flip value on that tick.
    before = str(int(bit) ^ edit)
    agreement, after = values[::2]
    event = None
    if stationary:
        _, trace = sample(row, ((t, 2, 1) for t in range(5434*n+20)), backend, flip=flip)
        event = onset(trace)

    # The alternative source tape is used only for comparison with the sample.
    other = left[:k]+before+left[k+1:]
    rank, f, g = source(other, right, k)
    if bit != left[k] or f[0] != before or g[0] != after:
        raise AssertionError((bit, f, g))
    if agreement != str(int(before == right[k])):
        raise AssertionError("incorrect prefix register")
    if stationary and event != (5434*n+15 if verify(other, right) is not None else None):
        raise AssertionError(event)
    return Replay(used, rank, before, after, g[1], agreement, event)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("--backend", default="auto")
    p.add_argument("--index", type=int, default=0)
    p.add_argument("--stationary", action="store_true")
    args = p.parse_args()
    for changed in (False, True):
        print("edited" if changed else "ordinary",
              replay(args.left, args.right, args.index, args.backend,
                     edit=changed, stationary=args.stationary))
