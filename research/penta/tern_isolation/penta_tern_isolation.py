"""Check a stream of 13-tick turns for possible late-to-early transmission."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import seed
from research.penta.delay.penta_delay import board as transmitter
from research.penta.tern_window.penta_tern_window import compile_prefix, example
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1 << 16)
def witness(q):
    """First failure of Dense.safe's cut-10 check, or None if protected."""
    if not 0 <= q < 1 << 19:
        raise ValueError("turn needs 19 bits")
    for a in (0, 1):
        w = q << 1 | a
        target = _evolve(w, 10) & 127
        for b in range(1, 128):
            if _evolve(w | b << 20, 10) & 127 != target:
                return a, b
    return None


class Check(NamedTuple):
    mode: str
    openings: tuple
    original: str
    modified: str
    first_changed_pin: int | None
    first_changed_packet: int | None


def inspect(row, k, j, backend="auto"):
    """Screen the ordinary run. Then flip the actual output. No other edits."""
    if k < 0 or j <= k:
        raise ValueError("need a later destination")
    source = (39*k+8, -18*k-1)
    commands = [(13*m, -6*m-19, 19) for m in range(3*k+1, 3*j)]
    checks = [(39*i, -18*i-1, 9) for i in range(k+1, j+1)]
    mode, raw = sample(row, commands, backend)
    openings = []
    for m, bits in enumerate(raw, 3*k+1):
        q = int(bits[::-1], 2)
        if witness(q) is not None:
            openings.append((m, q))

    _, clean = sample(row, checks, backend)
    _, altered = sample(row, checks, backend, flip=source)
    pin = packet = None
    for i, (a, b) in enumerate(zip(clean, altered), k+1):
        if a[0] != b[0] and pin is None:
            if not openings or openings[0][0] >= 3*i:
                raise AssertionError("change without an opening")
            pin = i
        if a[1:] != b[1:] and packet is None:
            packet = i
    return Check(mode, tuple(openings), clean[-1], altered[-1], pin, packet)


def prepared(n, backend="auto"):
    """Finite prefixes that agree on their common western interval."""
    board, w = example()
    if n < 1:
        raise ValueError("empty prefix")
    commands = compile_prefix(board, w, n)
    return Row(seed(commands, len(commands), backend), -57*len(commands))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    k, j = 5, 20
    for row in (prepared(1, args.backend), transmitter(k, j, 1, backend=args.backend)):
        print(inspect(row, k, j, args.backend))
