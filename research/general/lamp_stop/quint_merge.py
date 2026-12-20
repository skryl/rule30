"""Every transformation of five states, including irreversible erasure."""

from collections import deque
from functools import lru_cache

from research.general.lamp_stop import quint
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

INITIAL = quint.INITIAL
PERIOD = quint.PERIOD
DRIFT = quint.DRIFT
ACTIONS = dict(quint.ACTIONS, E=(0, 1, 2, 1, 4))
CARDS = dict(quint.CARDS, E=((0xcc0ce, 0x1c3d), (0x3333b, 0x1472), (0xbbb8e, INITIAL[0])))
LENGTH = 14


@lru_cache(maxsize=1)
def _table():
    table = {quint.IDENTITY: ""}
    queue = deque([quint.IDENTITY])
    while queue:
        state = queue.popleft()
        for op in "PQE":
            result = tuple(ACTIONS[op][s] for s in state)
            if result not in table:
                queue.append(result)
                table[result] = table[state]+op
    if len(table) != 3125 or max(map(len, table.values())) != LENGTH:
        raise RuntimeError("unexpected transformation set")
    return table


def code(mapping):
    """Shortest PQE word in breadth-first order, padded on the right with I."""
    try:
        return _table()[tuple(mapping)].ljust(LENGTH, "I")
    except KeyError as e:
        raise ValueError("expected five outputs in 0 through 4") from e


def install(program, state=0, *, j=0, east="0"):
    if state not in quint.IDENTITY or set(program) - set(ACTIONS):
        raise ValueError("expected a state in 0 through 4 and a program over IPQE")
    data = quint._prepare(program, CARDS, align="1" if j % 2 == 0 else "")
    data += quint._bits(INITIAL[state])
    return Row(data, j+1-len(data), "10" if j % 2 == 0 else "01", east)


def replay(program, state=0, *, j=0, east="0", backend="auto", flip=None):
    """Observe the ordinary 14 sites and four one-hot command sites."""
    x = install(program, state, j=j, east=east)
    reads = [(PERIOD*i, j+DRIFT*i-24, 25) for i in range(len(program)+1)]
    engine, data = sample(x, reads, backend, flip=flip)
    raw = tuple(window[-14:] for window in data)
    labels = {"1000": "I", "0100": "P", "0010": "Q", "0001": "E"}
    actions = "".join(labels.get(w[1]+w[9]+w[0]+w[2], "?") for w in data[:-1])
    names = {quint._bits(word): str(i) for i, word in enumerate(INITIAL)}
    states = "".join(names.get(word, "?") for word in raw)

    def column(i):
        return "".join(word[i] for word in raw)

    return quint.Result(engine, states, column(11), column(10), column(9), actions, raw)


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--program", help="IPQE instruction string")
    source.add_argument("--mapping", nargs=5, type=int, metavar=("A", "B", "C", "D", "E"))
    cli.add_argument("--state", choices=quint.IDENTITY, type=int, default=0)
    cli.add_argument("--origin", type=int, default=0)
    cli.add_argument("--east", default="0")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    program = args.program if args.mapping is None else code(args.mapping)
    print(program)
    print(replay(program, args.state, j=args.origin, east=args.east, flip=args.flip))
