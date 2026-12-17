"""A source-independent physical test of the four-phase growing program."""
from argparse import ArgumentParser

from research.forward_loom.switch.forward_loom_switch import build, encode, replay
from research.general.rule30.rule30 import binary

KEEP = (0, 1, 2)
RAISE = (0, 0, 0)
SAVED = (0, 1, 1)
CHECK = (0, 0, 2)


def commands(word):
    """One per bit in a fixed permutation. State 2 starts each run."""
    r = len(binary(word)) % 4
    tables = ((SAVED, RAISE, KEEP, RAISE)[r],
              (CHECK, KEEP, RAISE, RAISE)[r], KEEP, RAISE)
    return [f if b == "1" else KEEP
            for m, f in enumerate(tables) for b in word[m::4]]


def operations(word):
    return build(commands(word))


def row(word):
    """Full fixed-tail encoding. Replay clips to the required cone."""
    return encode(operations(word), 2)


def detected(word):
    """The proved language criterion, unused by the encoder."""
    r = len(binary(word)) % 4
    a, b, d = ("1" in word[i::4] for i in (0, 1, 3))
    return d or (a and b, a, b, a or b)[r]


def check(word, backend="auto"):
    mode, state, alarm = replay(operations(word), 2, backend=backend)
    expected = 21736*len(word)+16 if detected(word) else None
    if expected != alarm:
        raise AssertionError((word, expected, alarm))
    return mode, state, alarm


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(args.word, check(args.word, args.backend))
