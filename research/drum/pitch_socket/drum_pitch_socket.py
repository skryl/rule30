"""Two independently writable physical arrival cells with a recurring NAND output."""

from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.drum.pitch_duplex.drum_pitch_duplex import calendar, segment
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Entry, repeat, quiet, quiet swap, leave, leave swap.
GROUPS = (
(152106, 473004, 153202, 153035, 421434, 153202, 152899, 494063,
     153202, 154672, 126345, 153202, 154431, 219270, 153202),
    (152939, 448445, 153202, 152943, 27464, 153202, 152899, 358672,
     153202, 154628, 168368, 153202, 154431, 219270, 153202),
    (152943, 27464, 153202, 152950, 382448, 153202, 152896, 425083,
     153202, 154431, 219270, 153202, 152899, 358672, 153202),
    (152943, 27464, 153202, 152920, 139966, 153202, 152899, 219270,
     153202, 154431, 219270, 153202, 152899, 358672, 153202),
    (152939, 448445, 153202, 153035, 421434, 153202, 152899, 494063,
     153202, 154683, 41298, 153202, 152899, 358672, 153202),
    (152950, 382448, 153202, 152898, 179793, 153202, 152899, 494063,
     153202, 154683, 41298, 153202, 152899, 358672, 153202),
)


def commands(size, preload, j):
    active, r = calendar(size, preload, j)
    _, t = calendar(size, preload, j+1)
    return (GROUPS[0 if active else 2] + GROUPS[1 if active else 2]*(4*size-2) +
            GROUPS[2 + 2*active + (r ^ t)])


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
    """Include the first three commands of the last sample in the horizon."""
    if slots <= 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("need a positive slot count and binary inputs")
    west = stock(size, preload, slots+1, backend)
    base = Row(west + f"{320585:020b}"[::-1], -7-len(west), left)
    first = base.start+17
    _, (prefix,) = sample(base, [(17, first, 5-first)], backend)
    data = list(prefix)
    data[-1-first] = str(int(a))
    data[2-first] = str(int(b))
    return Row("".join(data), first, left, right)


def replay(size, preload, a, b, backend="auto", left="0", right="0", *,
           slots=None, trials=True):
    """Sample each pin and the two lamp columns. Run interventions separately."""
    width = 20*size
    if slots is None:
        slots = width+9+preload
    row = install(size, preload, a, b, slots, backend, left, right)
    count = slots*width
    cells = [(39*k, -1-18*k, 6) for k in range(count+1)]
    lamps = {k: (39*k+8, -1-18*k, 1) for k in range(count) if k % 5 in (2, 4)}
    windows = sorted(cells+list(lamps.values()))
    name, answers = sample(row, windows, backend)
    raw = dict(zip(windows, answers))
    boundaries = cells[::width]

    def check(j, text, a, b):
        active, turn = calendar(size, preload, j)
        first, second = (b, a) if turn else (a, b)
        pin = first if active else 0
        if int(text[0]) != pin:
            raise AssertionError(("pin", j, text, pin))
        if active:
            nand = int(not (j and first and second))
            if (int(text[3]), int(text[5])) != (second, nand):
                raise AssertionError(("second, NAND", j, text, second, nand))
        return pin

    trace = []
    for j, window in enumerate(boundaries):
        active, turn = calendar(size, preload, j)
        pin = check(j, raw[window], a, b)
        if active:
            trace.append((j, pin))
        if j == slots:
            break
        for i in range(width):
            k = j*width+i
            if i and raw[cells[k]][0] != "0":
                raise AssertionError(("extra pin", j, i))
            value = pin if i % 5 == 4 and i < width-5 else 0
            if k in lamps and int(raw[lamps[k]]) != value:
                raise AssertionError(("lamp", j, i))
        if active:
            k = j*width+(9 if turn else 4)
            dest = k+preload
            if dest <= slots and raw[lamps[k]] != raw[boundaries[dest]][0]:
                raise AssertionError(("affine transfer", k, dest))

    checks = 0
    if trials:
        for j, source in enumerate((4, width+9)):
            if j >= slots:
                continue
            _, words = sample(row, boundaries[j+1:], backend, flip=lamps[source][:2])
            for pos, text in enumerate(words, j+1):
                check(pos, text, a ^ (j == 0), b ^ (j == 1))
            checks += 1
        for j, _ in trace:
            if not j or j >= slots:
                continue
            _, turn = calendar(size, preload, j)
            t, x, _ = boundaries[j]
            for mask in (1, 2, 3):
                flips = [(t, x+3*i) for i in (0, 1) if mask & (1 << i)]
                av = a ^ ((mask >> turn) & 1)
                bv = b ^ ((mask >> (not turn)) & 1)
                probes = [lamps[j*width+4]] + boundaries[j+1:]
                _, words = sample(row, probes, backend, flips=flips)
                if int(words[0]) != (bv if turn else av):
                    raise AssertionError(("post-write lamp", j, mask))
                for pos, text in enumerate(words[1:], j+1):
                    check(pos, text, av, bv)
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
    print("backend, blocks, active (slot, pin) pairs, separate interventions")
    print(replay(args.size, args.preload, *map(int, args.pair), args.backend,
                 trials=not args.ordinary_only))
