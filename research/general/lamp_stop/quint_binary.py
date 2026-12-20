"""One raw command bit at each boundary of a five-state permutation register."""

from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import quint
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PERIOD = 70
DRIFT = -28
ACTIONS = {"0": (1, 3, 0, 2, 4), "1": (3, 4, 1, 2, 0)}
INITIAL = (0x16ff, 0x0cff, 0x23ff, 0x1bff, 0x38ff)
# Exact pairs from LampStopQuintBinaryCards.lean, incoming state 0.
CARDS = {
    "0": ((0x3ec03, 0x2bf2), (0xccf8e, 0x291f), (0x3bec3, 0x1f14),
          (0xee0cc, 0x27f0), (0xc3330, 0x3739), (0xe3ecf, quint.INITIAL[1]),
          (0xee0ce, INITIAL[1])),
    "1": ((0x3ec03, 0x0a72), (0x33b8e, 0x3a1f), (0xb0ec3, 0x2d14),
          (0xf80cc, 0x0df0), (0xefb30, 0x0c39), (0x0cecf, quint.INITIAL[3]),
          (0x330ce, INITIAL[3])),
}


@lru_cache(maxsize=1)
def _table():
    table = {quint.IDENTITY: ""}
    for _ in range(10):
        words = {}
        for prev, word in table.items():
            for op, action in ACTIONS.items():
                words.setdefault(tuple(action[i] for i in prev), word + op)
        table = words
    if len(table) != 120:
        raise RuntimeError("expected every permutation at length ten")
    return table


def code(permutation):
    """First ten-bit word in lexicographic order for this permutation."""
    try:
        return _table()[tuple(permutation)]
    except KeyError as e:
        raise ValueError("expected a permutation of 0 through 4") from e


def stock(program, j=0):
    return quint._prepare(binary(program), CARDS, align="1" if j % 2 == 0 else "")


def install(program, state=0, *, j=0, east="0"):
    if state not in quint.IDENTITY:
        raise ValueError("state must be in 0 through 4")
    patch = stock(program, j) + quint._bits(INITIAL[state])
    return Row(patch, j+1-len(patch), left="10" if j % 2 == 0 else "01", right=east)


@dataclass(frozen=True)
class Result:
    engine: str
    states: str
    actions: str
    marks: str
    words: tuple[str, ...]


def replay(program, state=0, *, j=0, east="0", backend="auto", flip=None):
    """Sample raw registers, instructions and intermediate state-0 pins.

    The optional flip=(tick, site) is applied after sampling the given tick.
    """
    row = install(program, state, j=j, east=east)
    reads = []
    for i in range(len(program)):
        reads.append((PERIOD*i, j+DRIFT*i-14, 15))
        reads.append((PERIOD*i+60, j+DRIFT*i-26, 1))
    reads.append((PERIOD*len(program), j+DRIFT*len(program)-13, 14))
    engine, windows = sample(row, reads, backend, flip=flip)
    words = tuple(window[-14:] for window in windows[::2])
    names = {quint._bits(word): str(i) for i, word in enumerate(INITIAL)}
    return Result(engine, "".join(names.get(w, "?") for w in words),
                  "".join(w[0] for w in windows[:-1:2]), "".join(windows[1::2]), words)


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--program", help="binary instruction string")
    source.add_argument("--permutation", nargs=5, type=int, metavar=("A", "B", "C", "D", "E"))
    cli.add_argument("--state", choices=quint.IDENTITY, type=int, default=0)
    cli.add_argument("--origin", type=int, default=0)
    cli.add_argument("--east", default="0")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    script = args.program if args.permutation is None else code(args.permutation)
    print(script)
    print(replay(script, args.state, j=args.origin, east=args.east, flip=args.flip))
