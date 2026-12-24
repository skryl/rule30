"""Replay a physical two-stage switch and its fixed-site priority signal."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_switch.coupler_stripe_switch_table import template
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


BASE = "".join(str(w & 1) for w in template())
PINS = (-1, 0, 15, 16, 17, 18)
WORD = "001000010"


def boundary(j, side):
    return "".join(BASE[(j+side*i) % 980] for i in range(980))


def switch(bits, tail=""):
    if len(bits) != 6 or any(b not in (0, 1) for b in bits):
        raise ValueError("expected six independent input bits")
    cells = [BASE[j % 980] for j in range(-1, 50)]
    for j, b in zip(PINS, bits):
        cells[j+1] = str(b)
    return Row("".join(cells)+tail, -1, left=boundary(-2, -1))


def instruction(bits):
    u, v, a, b, c, d = bits
    if u:
        result = 0
    elif v:
        result = a | b
    else:
        result = (1, (1-a) & b, a ^ b, 1-(a & b))[2*c+d]
    first = 16 if u or v else 49
    second = ((140, 237) if first == 16 else (93, 57))[result]
    return first, second, result


def inspect(bits, backend="auto", tail=""):
    row = switch(bits, tail)
    u, v, a, b, _, _ = bits
    k, j, result = instruction(bits)
    times = [1]+list(range(350, 357))+list(range(1900, 1922))
    windows = [(t, -t, j+2) for t in times]
    engine, frames = sample(row, windows, backend)
    if int(frames[0][0]) != u | v or int(frames[0][16]) != a | b:
        raise AssertionError("incorrect first OR")
    if int(frames[1][k]) != (result ^ (k == 49)):
        raise AssertionError("wrong stored message")

    def lows(start, end):
        ys = frames[start:start+7]
        return tuple(i for i in range(end) if all(r[i] == "0" for r in ys))

    if lows(1, k) != (k-1,) or lows(8, j) != (k-1, j-1):
        raise AssertionError(("wrong first two guards", bits, k, j))
    samples = frames[8:]
    for s, now in enumerate(samples[:-1]):
        old = int(now[j])
        if int(samples[s+1][j]) != old ^ int(now[j-2]) or now[j-1] != "0":
            raise AssertionError(("wrong control", s))
        if s+7 < len(samples):
            later = samples[s+7]
            if now[:j] != later[:j] or int(later[j]) != old ^ result:
                raise AssertionError(("wrong period or memory", bits, s))
    return engine, k, j, result


def entries(a, b):
    a, b = set(a), set(b)
    if any(i < 0 for i in a | b):
        raise ValueError("negative address")
    cells = list(BASE*(1+max(a | b, default=-1)))
    for i in a:
        cells[980*i] = "0"
    for i in b:
        cells[980*i+15] = "1"
    return Row("".join(cells), left=boundary(-1, -1), right=BASE)


def first(raw):
    """Read only the stationary word and the following endpoint value."""
    for i, frame in enumerate(raw[:-1]):
        if frame[2:11] == WORD:
            return i, int(raw[i+1][10])
    return None


def priority(a, b, backend="auto"):
    a, b = set(a), set(b)
    row = entries(a, b)
    if not (a or b):
        windows = [(t, 0, 988) for t in range(7)]
        name, data = sample(row, windows, backend)
        if any(WORD in phase for phase in data):
            raise AssertionError("idle marker")
        return name, None, None, None
    n = min(a | b)
    bit = int(n in a)
    # This bound is for replay only. The detector above just looks for the word.
    stop = 980*n+2100
    windows = [(t, -1912, 12) for t in range(stop+1)]
    k = 980*n+(57 if bit else 237)
    windows += [(t, -t-1, k+2) for t in (1900, 1907)]
    windows.sort()
    name, data = sample(row, windows, backend)
    old, new = [line for line in data if len(line) > 12]
    if old[:-1] != new[:-1] or old[-1] == new[-1]:
        raise AssertionError("wrong first seven-tick disagreement")
    frames = [line for line in data if len(line) == 12]
    t = 980*n+(1953 if bit else 2081)
    if first(frames) != (t, bit):
        raise AssertionError(("wrong first event", first(frames), n, bit))
    if int(frames[t][0]) != 1-bit or int(frames[t][-1]) != 1-bit:
        raise AssertionError("wrong side bits")
    return name, k, t, bit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=2)
    parser.add_argument("l", type=int, nargs="?", default=1)
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.table:
        for bits in product((0, 1), repeat=6):
            name, k, j, result = inspect(bits, args.backend)
            print(f"{name}  {''.join(map(str, bits))}  first {k}  second {j}  "
                  f"seven-tick XOR {result}")
        return
    name, k, t, bit = priority([args.k], [args.l], args.backend)
    print(f"{name}  first seven-tick difference on moving site {k}")
    print(f"{WORD} at sites -1910 through -1902 on tick {t}")
    print(f"{args.k} <= {args.l} gives {bit} at site -1902 on tick {t+1}")


if __name__ == "__main__":
    main()
