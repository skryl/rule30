"""Place the Duel contact using three additive weights from literal frames."""

from argparse import ArgumentParser

from research.general.rule30.rule30 import binary


def series(p, c, k):
    return c*((1 << (p*k))-1)//((1 << p)-1)


def baseline(length):
    blocks = length//14-2
    initial = 2513169434933 + ((series(42, 2513173629220, blocks)
                                + (2515316918564 << (42*blocks))) << 42)
    final = 2341 + ((series(21, 1198374, blocks)
                     + (1199396 << (21*blocks))) << 12)
    return (final << (3*(length+3))) - initial


def middle(length, m):
    return ((14 << (3*(length+3)+12+21*(m+1))) + (4194288 << (42*(m+2))))


def lead(length, bit):
    if bit:
        return (2 << (3*(length+3))) - 2147483632
    return 1198388 << (3*(length+3)+12+21*(length//14-1))


def weights(word):
    """Domain: (D or E), U^(m+1), D, U^n, E in literal frames."""
    length = len(binary(word))
    if length < 56 or length % 14:
        raise ValueError("expected a sequence of at least four frames")
    count = 0
    for i in range(14, length, 14):
        if word[i+7] != "1":
            break
        count += 1
    if not count:
        raise ValueError("missing initial U")
    return baseline(length), middle(length, count-1), lead(length, int(word[10]))


def contact(word):
    return sum(weights(word)) << 28


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="chronological literal bits")
    args = parser.parse_args()
    print(contact(args.word))
