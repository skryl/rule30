"""Four successive Rule 30 launch checks and the sharp 22-tick limit."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import B, LOCKED, NAMES

SEED = 0x7b4d547f0ea9c7f2a


def patch(a, b, c, d):
    if any(x not in (0, 1) for x in (a, b, c, d)):
        raise ValueError("expected four binary controls")
    return SEED ^ (a << 34) ^ (b << 35) ^ (b << 37) ^ (c << 48) ^ (d << 68)


def replay(a, b, c, d, site=137, suffix="", backend="auto", flip=False):
    """Replay one orbit through the receiver crossing, or the same duration if quiet."""
    if site < 137 or (flip and (a or b or c)):
        raise ValueError("start at least 137 sites east, flip only on the last attempt")
    row = Row(bits(patch(a, b, c, d), 69)+binary(suffix), site, WEST_TAIL)
    stop = 230+65*((site+26)//19+1)
    windows = [(t, 0, 1) for t in range(stop+1)]
    windows.extend((11*k, site+k, 40) for k in range(8))
    engine, raw = sample(row, sorted(windows), backend, flip=(55, site+43) if flip else None)
    trace = "".join(x for x in raw if len(x) == 1)
    alarm = next((t for t in range(137, len(trace)) if trace[t] != trace[t-137]), None)
    words = [int(x[::-1], 2) for x in raw if len(x) == 40]
    path = ""
    for w in words:
        state = NAMES[w & 0xffffffff]
        path += state
        if state not in "AB":
            break
    events = (a, b, c, int(d == flip))
    first = next((k for k, v in enumerate(events) if v), None)
    scores = []
    for i, v in enumerate(events):
        w = words[2*i]
        if i == 3:
            if (words[5] >> 38 & 1) != d:
                raise AssertionError(("wrong generated control", words[5], d))
            if not v:
                if w & 0xffffffff != LOCKED:
                    raise AssertionError(("expected quiet lock", path))
                break
        if w % (1 << 35) != B | (v << 34):
            raise AssertionError(("wrong slot", i, v, hex(w)))
        if v:
            break
        scores.append(rank(w >> 35))
    if (alarm is None) != (first is None) or any(x <= y for x, y in zip(scores, scores[1:])):
        raise AssertionError((scores, path, first, alarm))
    return engine, path, scores, alarm


def rank(i):
    return 1 if i == 16 else 2 if i in (14, 22, 30) else 0


@lru_cache(maxsize=256)
def projection(x, n, m):
    """All m-cell outputs after 11 ticks given n known input cells."""
    values = set()
    for extension in range(1 << (m+22-n)):
        z = x | (extension << n)
        for _ in range(11):
            z ^= (z >> 1) | (z >> 2)
        values.add(z % (1 << m))
    return sorted(values)


def lean_table():
    """Regenerate the checked relation, forgetting unknown correlations at tick 11."""
    lines = ["def rows : Nat → List (Nat × List Nat)"]
    for p in range(32):
        lines.append(f"  | {p} => [")
        for y in projection((B >> 2) | (p << 33), 38, 28):
            ends = projection(y, 28, 18)
            for z in ends:
                if (z & 8191) == 0x3aa and rank(z >> 13) >= rank(p):
                    raise AssertionError(("missing descent", p, y, z))
            lines.append(f"      ({hex(y)},[{','.join(map(hex, ends))}]),")
        lines[-1] = lines[-1][:-1]+"]"
    lines.append("  | _ => []")
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    if args.table:
        print(lean_table())
        return
    if not EXE.is_file():
        parser.error("make orbit_fast")
    print("a b c d, backend, marker path, empty-check ranks, first fixed-site clock break")
    for inputs in product(range(2), repeat=4):
        print(*inputs, *replay(*inputs, backend=args.backend))


if __name__ == "__main__":
    main()
