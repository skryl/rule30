"""Check the mixed cyclic tag family with a fixed 728-cell western period."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.siren.hidden_tile_siren import COLUMNS
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import replay as grid_replay
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import PERIOD, UNIT


MOTIF = "1111000"


def instructions(word):
    """Only following literals, terminal markers and even/odd positions."""
    if set(word) - {"0", "1"}:
        raise ValueError("expected a binary tape")
    size = 7*(1+len(word)//7)
    return tuple((k % 2 == 0, word[k+1:k+2] or "E") if k < len(word) else None
                 for k in range(size))


def raw_slot(length, command):
    return command if command <= length else 7*(1+length//7)+command-length-1


def read_field(site, ticks):
    """Sites below 0 of the terminal field, with its eastern pin at −1."""
    if site >= 0:
        raise ValueError("the field protects only negative sites")
    i = -site-1
    return (COLUMNS[i if i < 9 else 9+(i-9) % 728] >> (ticks % 14)) & 1


def production(weights, k, bit):
    if bit == "0" or k % 2:
        return ""
    return MOTIF * weights[(k//2) % len(weights)]


@dataclass(frozen=True)
class Boundary:
    index: int
    slot: int
    head: str
    length: int
    appended: int


def check(word, steps=49, weights=(1,), *, physical=None):
    """Compare a literal FIFO to the decoded heads and exact raw report slots."""
    if not weights or any(not isinstance(n, int) or n <= 0 for n in weights):
        raise ValueError("each even phase needs a positive number of blocks")
    if steps < 0:
        raise ValueError("expected a nonnegative command count")
    length = len(word)
    end = len(instructions(word))
    occupied = "1" in word[::2]
    reports = () if occupied else tuple(UNIT*k+PERIOD for k in range(length, end))
    if physical is not None:
        observed = tuple(UNIT*k+PERIOD for k, r in enumerate(physical) if r.pulse)
        if observed != reports or len(physical) != end:
            raise AssertionError((observed, reports))
    history = []
    tape = word
    for k in range(steps):
        if not tape:
            if k != length or not reports:
                raise AssertionError(("early or missed halt", k))
            break
        j = raw_slot(length, k)
        if k <= length:
            head = (physical[j].queue if physical is not None else word[k:] or "1")[0]
        else:
            age = UNIT*(j-end)
            if read_field(-1, age) != 1:
                raise AssertionError(("missing carrier", j))
            head = str(read_field(-16, age))
        if head != tape[0]:
            raise AssertionError(("head", k, tape, head))
        if k >= length and (k-length) % 7 == 0 and len(tape) < k-length+7:
            raise AssertionError(("growth", k, len(tape)))
        block = production(weights, k, head)
        history.append(Boundary(k, j, head, len(tape), len(block)))
        tape = tape[1:]+block
    return tuple(history), reports


def replay(word, steps=49, weights=(1,), *, data="1", backend="auto"):
    """Replay each exact Grid cone. The protected continuation is table driven."""
    engine, raw = grid_replay(word, len(instructions(word)), backend, data=data, cyclic=True)
    history, reports = check(word, steps, weights, physical=raw)
    return engine, history, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--steps", type=int, default=49)
    parser.add_argument("--weights", type=int, nargs="+", default=[1])
    parser.add_argument("--raw", action="store_true", help="also evolve every Grid slot")
    parser.add_argument("--data", default="1", help="arbitrary initial east for raw mode")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.raw:
        name, trace, hits = replay(args.word, args.steps, args.weights,
                                   data=args.data, backend=args.backend)
        print(name)
    else:
        trace, hits = check(args.word, args.steps, args.weights)
    for item in trace:
        print(item)
    print("plate", hits)
