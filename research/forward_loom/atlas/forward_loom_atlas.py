"""Simultaneous Rule 110 outputs on eastbound rays of Rule 30."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.scan.forward_loom_braid_scan import board, rule110
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def timing(outputs):
    """First three checkpoints. The fourth exceeds a petabyte of integer digits."""
    if outputs not in range(1, 4):
        raise ValueError("supply a checkpoint count from one through three")
    turn = 0
    for _ in range(outputs):
        yield 15*turn+11, -24*turn-12
        if turn <= 1:
            turn += 1 if not turn else 1 << 54


def commands(bits, gaps):
    """One original bit per spacing block, on its last turn only."""
    bits = binary(bits)
    if len(bits) != len(gaps)+3:
        raise ValueError("expected three initial bits and one new bit per gap")
    moves = []
    for b, distance in zip(bits[3:], gaps):
        if distance == 1:
            moves.append(("scan", b))
        elif distance >= 4 and distance % 2 == 0:
            moves.extend((("scan", "0"), ("count", "0"), ("count", "0")))
            moves.extend(("half", "0") for _ in range(distance-4))
            moves.append(("half", b))
        else:
            raise ValueError("gaps must be one or even and at least four")
    return moves+[("scan", "0")]


def initial(bits, gaps, backend="auto"):
    moves = commands(bits, gaps)
    modes, pins = zip(*moves)
    x = board(bits[:3]+"".join(pins), modes, east=word(1055, 11), backend=backend)
    return Row(x.data[12:], x.start+12)


@dataclass(frozen=True)
class Trace:
    backend: str
    emitted: str
    tick: int
    sites: tuple[int, ...]
    simultaneous: str


def replay(bits, *, gaps=None, backend="auto", flip=None):
    """Default runs the exact first one or two checkpoints.

    Custom shorter gaps test the serial scan and waiting logic. They have
    no general simultaneous readback guarantee. flip changes one real
    emission, after the sample at its first tick.
    """
    full = gaps is None
    if full:
        if len(bits) not in (3, 4):
            raise ValueError("the third checkpoint needs over 10**16 turns")
        gaps = (1,)*(len(bits)-3)
    x = initial(bits, gaps, backend)
    turns = [0]
    for distance in gaps:
        turns.append(turns[-1]+distance)
    serial = [(15*k+11, -9*k-1, 1) for k in turns]
    end = serial[-1][0]
    sites = tuple(end-24*k-12 for k in turns)
    if flip is not None and not 0 <= flip < len(turns)-1:
        raise ValueError("the edited answer must precede the last one")
    edit = serial[flip][:2] if flip is not None else None
    name, data = sample(x, serial+[(end, j, 1) for j in sites], backend, flip=edit)
    emitted = "".join(data[:len(turns)])
    answers = "".join(data[len(turns):])
    expected = "".join(str(rule110(*map(int, bits[i:i+3]))) for i in range(len(turns)))
    if flip is None and emitted != expected:
        raise AssertionError("serial scan")
    if full and flip is None and answers != expected:
        raise AssertionError("simultaneous row")
    if full and flip is not None and answers[flip] == expected[flip]:
        raise AssertionError("missing causal change")
    return Trace(name, emitted, end, sites, answers)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0111")
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    print(replay(args.bits, flip=args.flip))
