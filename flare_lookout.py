"""Three-state receiver with an open eastern input in a period-143 field."""

from argparse import ArgumentParser

from compass_queue_flare import bit
from flare_intercept import clocks
from orbits import sample
from rule30 import Row

STATES = (6, 10, 14)
WEST = "".join(bit(144-j) for j in range(143))


def board(word, right="0"):
    if word < 0 or word % 16 not in STATES:
        raise ValueError("the first four cells must encode 6, 10 or 14")
    return Row(f"{word:b}"[::-1], 107, WEST, right)


def replay(word, rounds, backend="auto", right="0"):
    if rounds < 0:
        raise ValueError("negative observation count")
    row = board(word, right)
    engine, cells = sample(row, [(11*i, 107, 4) for i in range(rounds+1)], backend)
    history = []
    hit = None
    for i, v in enumerate(cells):
        state = int(v[::-1], 2)
        if state % 2:
            hit = 11*i
            break
        if state not in STATES:
            raise AssertionError("no matching return state")
        history.append(state)
    through = 11*rounds if hit is None else hit+205
    found = clocks(row, through, backend)
    expected = (None, None) if hit is None else (hit+204, hit+205)
    if found != expected:
        raise AssertionError((found, expected))
    return engine, history, hit, found


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", type=lambda x: int(x, 0), nargs="?", default=6)
    parser.add_argument("--rounds", type=int, default=250)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, args.rounds, args.backend))
