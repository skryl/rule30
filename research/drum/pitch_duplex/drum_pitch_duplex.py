"""Two overlapping physical transmissions on the Pitch affine dates."""

from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Five-block groups, in order of cold start, second entry, live, quiet.
GROUPS = (
    (153202, 152110, 366707, 153202, 152112, 512751, 153202, 153202,
     153202, 153269, 369818, 153202, 153202, 153202, 153202),
    (153202, 153202, 153202, 153277, 171174, 153202, 152283, 433902,
     153202, 153269, 369818, 153202, 153202, 153202, 153202),
    (152112, 63047, 153202, 153202, 153445, 169116, 153202, 153202,
     153202, 153269, 369818, 153202, 153202, 153202, 153202),
    (152112, 427779, 153202, 153202, 153202, 152995, 117592, 153202,
     153202, 153202, 153450, 342928, 153202, 153202, 153202),
)
# Ending index 2*next_active + swap.
ENDINGS = (
    (153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202,
     153202, 153202, 153202, 153202, 153202, 153202, 153202),
    (152112, 63047, 153202, 153202, 153202, 152100, 170114, 153202,
     153202, 153202, 153357, 218501, 153202, 153202, 153202),
    (152112, 63047, 153202, 152112, 427779, 153202, 153202, 153202,
     153259, 100031, 153202, 153202, 153202, 152897, 439978),
    (152112, 63047, 153202, 152112, 63047, 153202, 153202, 153202,
     153259, 100031, 153202, 153202, 153202, 152897, 439978),
)
DOOR = (156745, 1008713, 40009, 253001)
CORE = (975945, 730185, 107593, 205897)


def calendar(size, preload, j):
    """Return activation and orientation. After the initial pair, repeat every 20."""
    if size < 2 or preload < 0 or j < 0:
        raise ValueError("size at least two, nonnegative preload and slot required")
    a = preload+4
    b = preload+20*size+9
    if j in (0, a):
        return True, False
    if j == 1:
        return True, True
    if j < b:
        return False, False
    return (j-a) % 20 == 0 or (j-b) % 20 == 0, (j-b) % 20 == 0


def commands(size, preload, j):
    active, r = calendar(size, preload, j)
    nxt, t = calendar(size, preload, j+1)
    initial = 0 if j == 0 else (1 if active else 3)
    return (GROUPS[initial] + GROUPS[2 if active else 3]*(4*size-2) +
            ENDINGS[2*nxt + (r ^ t)])


@lru_cache(maxsize=32)
def segment(seq):
    """Compute one stable command boundary and its two-bit trace."""
    s = strip(seq)
    x = int(s[::-1], 2)
    border = []
    for _ in range(13*len(seq)):
        border.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    return s, tuple(border)


@lru_cache(maxsize=4)
def stock(size, preload, slots, backend):
    """Batch the inverse by entire slots. Verify short cases against strip."""
    west = ""
    for j in reversed(range(slots)):
        s, border = segment(commands(size, preload, j))
        if not west:
            west = s
            continue
        if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
            prior = restore(len(border), west, border)
        else:
            drive = "".join(map(str, border))
            proc = run([INVERSE_EXE, backend], check=True, capture_output=True,
                       text=True, input=f"{len(border)}\n{drive}\n{west}\n")
            name, prior = proc.stdout.splitlines()
            if len(prior) != len(west) or backend not in ("auto", name):
                raise AssertionError("bad inverse trace")
        west = prior+s
    return west


def install(size, preload, a, b, slots, backend="auto", left="0", right="0"):
    if slots <= 0:
        raise ValueError("need at least one slot")
    initial = seed(b, a)
    west = stock(size, preload, slots, backend)
    return Row(west + f"{initial:020b}"[::-1], -12-len(west), left, right)


def replay(size, preload, a, b, backend="auto", left="0", right="0", *,
           slots=None, trials=True):
    """Check all measured columns, plus each independent initial lamp edit."""
    width = 20*size
    targets = (4+preload, width+9+preload)
    if slots is None:
        slots = targets[1]
    row = install(size, preload, a, b, slots, backend, left, right)
    count = slots*width
    cells = [(39*k, -12-18*k, 20) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(cells+lamps)
    name, answers = sample(row, windows, backend)
    raw = {p: int(x[::-1], 2) for p, x in zip(windows, answers)}
    boundaries = cells[::width]

    def expected(j, a, b):
        if j == 0:
            return seed(b, a)
        active, turn = calendar(size, preload, j)
        first, second = (b, a) if turn else (a, b)
        return (DOOR if active else CORE)[2*first + second]

    trace = []
    for j, window in enumerate(boundaries):
        active, turn = calendar(size, preload, j)
        if raw[window] != expected(j, a, b):
            raise AssertionError(("boundary", j, raw[window]))
        pin = raw[window] >> 11 & 1
        if active:
            trace.append((j, pin))
        if j == slots:
            break
        for i in range(width-5):
            k = j*width+i
            if (raw[cells[k]] >> 11 & 1) != (pin if not i else 0):
                raise AssertionError(("pin", j, i))
            if i % 5 in (2, 4) and raw[lamps[k]] != (pin and i % 5 == 4):
                raise AssertionError(("lamp", j, i))
        if active:
            k = j*width+(9 if turn else 4)
            dest = k+preload
            if dest <= slots and raw[lamps[k]] != (raw[boundaries[dest]] >> 11 & 1):
                raise AssertionError(("affine transfer", k, dest))

    checks = 0
    if trials:
        for j, source in enumerate((4, width+9)):
            if j >= slots:
                continue
            _, words = sample(row, boundaries[j+1:], backend, flip=lamps[source][:2])
            for pos, text in enumerate(words, j+1):
                if int(text[::-1], 2) != expected(pos, a ^ (j == 0), b ^ (j == 1)):
                    raise AssertionError(("counterfactual", source, pos))
            checks += 1
    return name, count, trace, checks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--preload", type=int, default=2)
    parser.add_argument("--pair", choices=("00", "01", "10", "11"), default="10")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--ordinary-only", action="store_true")
    args = parser.parse_args()
    print("backend, blocks, active (slot, pin) pairs, separate lamp flips")
    print(replay(args.size, args.preload, *map(int, args.pair), args.backend,
                 trials=not args.ordinary_only))
