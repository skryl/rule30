"""Symbolic schedule after any number of sparse-tag pass delays."""

from argparse import ArgumentParser

from research.forward_loom.record.forward_loom_record import FIRST, LAST, weights
from research.general.sparse_tag.sparse_tag import frame, write

FRAMES = {frame(token): token for token in "UDE"}


def lift(d, xs):
    """Replace each token by a block of width 2^d ending in that token."""
    if d < 0 or set(xs) - set(FIRST):
        raise ValueError("expected nonnegative depth and U/D/E tokens")
    return "".join("U"*((1 << d)-1)+token for token in xs)


def raw(d, xs, b):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return write(lift(d, "DE"[b]+xs+"E"))


def decode(w):
    """Decode the delay and the interior frames on the stated domain."""
    if len(w) % 14:
        raise ValueError("incomplete frames")
    try:
        frames = "".join(FRAMES[w[i:i+14]] for i in range(0, len(w), 14))
    except KeyError as error:
        raise ValueError("unknown frame") from error
    q = 1 + len(frames) - len(frames.lstrip("U"))
    d = q.bit_length()-1
    if q != 1 << d or len(frames) < 2*q or len(frames) % q:
        raise ValueError("invalid frame spacing")
    line = frames[q-1::q]
    if line[-1] != "E" or lift(d, line) != frames:
        raise ValueError("expected a spaced line ending in E")
    return d, line[1:-1]


def plan(w):
    """The D/E choice in the leading block does not enter the two sums."""
    d, xs = decode(w)
    n = len(w)
    index = 2*n-14*(len(xs)+2)+3
    a = weights(lift(d, "E"+xs+"E"), FIRST, 42)+1
    b = 2343 + (weights(xs+"E", LAST, 21) << 12)
    return d, xs, index, (b << (3*index))-a


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("xs", help="interior U/D/E frames")
    args = parser.parse_args()
    data = raw(args.depth, args.xs, 0)
    depth, interior, i, age = plan(data)
    print("raw length", len(data), "passes", depth)
    print("interior", interior, "command", i, "strobe bits", age.bit_length())
