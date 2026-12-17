"""An all-time inequality receiver on the ordinary phase-34 pulse."""

from argparse import ArgumentParser

from research.forward_loom.escort.forward_loom_escort import inverse, target
from research.forward_loom.scale.forward_loom_scale import MARK, install
from research.forward_loom.weave.forward_loom_weave import pair, step

GAP = 612
SHUT = 24


def record(xs):
    """Literal instructions. A U contributes one balancing dash at the end."""
    if set(xs) - set("UD"):
        raise ValueError("expected U and D")
    return ("1" + "".join("1111" if c == "U" else "0000-" for c in xs)
            + "".join("-" for c in xs if c == "U"))


def score(word, bit):
    h = 0
    for c in word:
        if c == "-":
            bit ^= 1
        else:
            h += bit == int(c)
    return h


def guard():
    """The 1223 rays checked at the start of the final 635 wait ticks."""
    return inverse(0, 2*GAP - 1, (pair(2 - d) for d in range(1, GAP + 24)))


def west(phase, stop, extra):
    """Inverse for the three lower fields, independent of the input pin."""
    n = SHUT + extra
    shield = sum(target(i - n) << i for i in range(n))
    edge = []
    z = MARK
    for _ in range(SHUT):
        edge.append(z & 3)
        z = step(z)
    final = inverse(shield, n, reversed(edge)) | (MARK << n)
    n += 64
    corridor = inverse(final, n, [1]*GAP) | (1 << n)
    n += 2*GAP
    data = inverse(corridor, n, (pair(phase + t) for t in reversed(range(stop + GAP))))
    return data, n


def replay(word, k, bit, high=0, extra=12, flip=False):
    if extra < 0:
        raise ValueError("negative extra duration")
    x, pin, phase, stop = install(word, k, bit, high)
    lo, depth = west(phase, stop, extra)
    x = (x << depth) | lo
    end = stop + depth - 64
    reports = []
    for t in range(end + 1):
        if t == stop + GAP:
            if flip:
                x ^= 1 << depth
            edge = (x >> depth) & 1
        if (x >> (end - t)) & ((1 << 65) - 1) == MARK:
            reports.append(t)
        x = step(x)

    # These checks are independent of the installation and ordinary orbit.
    h = score(word, bit)
    if h < k:
        expected = 3887 + 80163*(len(word) - word.count("-")) + 954*word.count("-") + 4203*h
        if expected not in reports:
            raise AssertionError("missing early crossing")
    else:
        if edge != ((h > k) ^ flip):
            raise AssertionError("wrong edge at the second decision")
        if reports != ([stop + 2*GAP] if edge else []):
            raise AssertionError("unexpected late report history")
    return pin, stop, edge, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("threshold", type=int)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, args.threshold, args.bit, flip=args.flip))
