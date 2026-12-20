"""Five-symbol permutation register, with an exact closed Rule 30 installation."""

from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

WIDTH = 14
PERIOD = 30
DRIFT = -12
IDENTITY = (0, 1, 2, 3, 4)
ACTIONS = {"I": IDENTITY, "P": (3, 0, 4, 1, 2), "Q": (0, 1, 3, 4, 2)}
INITIAL = (0x3a62, 0x1262, 0x3662, 0x1062, 0x2262)
# The three pairs for each action give (current pressure, next word).
# Only state zero is used here, even for a later command in the program.
CARDS = {
    "I": ((0xcc0ce, 0x1742), (0xfb3ee, 0x0d39), (0xbbecf, INITIAL[0])),
    "P": ((0xcc0ce, 0x0418), (0xeecf8, 0x0e3d), (0xb833b, INITIAL[3])),
    "Q": ((0xcc0ce, 0x16fd), (0xcc3bb, 0x1539), (0xbbecf, INITIAL[0])),
}


@lru_cache(maxsize=1)
def _table():
    table = {IDENTITY: ""}
    queue = deque([IDENTITY])
    while queue:
        prev = queue.popleft()
        for action in "PQ":
            successor = tuple(ACTIONS[action][s] for s in prev)
            if successor not in table:
                queue.append(successor)
                table[successor] = table[prev]+action
    if len(table) != 120 or max(map(len, table.values())) != 9:
        raise RuntimeError("unexpected generator set")
    return table


def code(permutation):
    """Compile any permutation independently of the incoming state."""
    try:
        return _table()[tuple(permutation)].ljust(9, "I")
    except KeyError as e:
        raise ValueError("expected a permutation of 0 through 4") from e


def _bits(word):
    return f"{word:014b}"[::-1]


def _clock(code):
    return "".join(str(code >> (2*t) & 3) for t in range(10))


def stock(program, j=0):
    """Prepare just the western input, before choosing the live register."""
    if set(program) - set(ACTIONS):
        raise ValueError("expected I, P or Q")
    return _prepare(program, CARDS, align="1" if j % 2 == 0 else "")


def _prepare(program, cards, data="", align=""):
    """Reverse individual cards over any remaining western preparation."""
    for op in reversed(program):
        for pressure, word in reversed(cards[op]):
            target = align+data+_bits(word)
            data = _inverse(target, 10, _clock(pressure))[len(align):]
    return data


def install(program, state=0, *, j=0, east="0"):
    if state not in IDENTITY:
        raise ValueError("state must be in 0 through 4")
    patch = stock(program, j)+_bits(INITIAL[state])
    return Row(patch, j+1-len(patch), left="10" if j % 2 == 0 else "01", right=east)


@dataclass(frozen=True)
class Result:
    engine: str
    states: str
    marks: str
    second: str
    pins: str
    actions: str
    words: tuple[str, ...]


def replay(program, state=0, *, j=0, east="0", backend="auto", flip=None):
    """Read each 14-site interface. flip=(tick, site) is a diagnostic only."""
    row = install(program, state, j=j, east=east)
    reads = [(PERIOD*i, j+DRIFT*i-24, WIDTH+11) for i in range(len(program)+1)]
    engine, windows = sample(row, reads, backend, flip=flip)
    raw = [window[-WIDTH:] for window in windows]
    labels = {"100": "I", "010": "P", "001": "Q"}
    actions = "".join(labels.get(w[1]+w[9]+w[0], "?") for w in windows[:-1])
    names = {_bits(word): str(i) for i, word in enumerate(INITIAL)}
    states = "".join(names.get(word, "?") for word in raw)

    def column(i):
        return "".join(word[i] for word in raw)

    return Result(engine, states, column(11), column(10), column(9), actions, tuple(raw))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--program", help="sequence of I, P or Q")
    source.add_argument("--permutation", nargs=5, type=int, metavar=("A", "B", "C", "D", "E"))
    cli.add_argument("--state", choices=IDENTITY, type=int, default=0)
    cli.add_argument("--origin", type=int, default=0, help="initial register's east endpoint")
    cli.add_argument("--east", default="0")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    script = args.program if args.permutation is None else code(args.permutation)
    print(script)
    print(replay(script, args.state, j=args.origin, east=args.east, flip=args.flip))
