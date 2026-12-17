"""A literal half-adder that controls two consecutive Bobbin appends."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.conjoin.tag_relay_apex_conjoin import (
    LABELS, MESSAGES, OUTPUT, PAIRS, board, controls, dictionary, tick,
)

EARLY = (169582, 153)
PAIR = (288134, 76)
AGAIN = (288137, 75)
HEADS = ((304940, 137), (322170, 165))
READS = HEADS + ((339254, 144),)
WORDS = ("0000100", "100", "0100")
RESULTS = ("00", "10", "01")  # Xor bit first.


def _value(pair):
    if pair not in PAIRS:
        raise ValueError("expected two input bits")
    return pair.count("1")


def changes(value, target):
    """Sole edited cells, as (tick, site). Values are 0, 1 or 2."""
    if value not in range(3) or target not in range(3):
        raise ValueError("a sum is 0, 1 or 2")
    result = []
    if (value == 1) != (target == 1):
        result.append(PAIR)
    if value == 2 and target != 2:
        result.append((PAIR[0], PAIR[1]+1))
    if value != 2 and target == 2:
        result.append((AGAIN[0], AGAIN[1]+1))
    return tuple(result)


def certificates(value, target):
    """Rebuild both paths in ConjoinHalfCode, including the two free suffixes."""
    changes(value, target)
    face, edges = controls(6)
    j = LABELS[6][5+value]
    bits = face + word(MESSAGES[j], 38)
    z, width, first = _certificate(int(bits[::-1], 2), len(bits), edges[:112])
    if width < 239 or (z >> 217) & 3 != value:
        raise AssertionError("first sum")
    z &= (1 << 239)-1
    z = z & ~(3 << 217) | ((target == 1) << 217) | ((value == target == 2) << 218)
    for pair in edges[112:115]:
        if z & 3 != pair:
            raise AssertionError("intermediate western edge")
        z ^= (z >> 1) | (z >> 2)
    z &= (1 << 233)-1
    z |= (target == 2) << 214
    if (z >> 213) & 3 != target:
        raise AssertionError("second sum")
    z, width, last = _certificate(z, 233, edges[115:])
    phase = (LABELS[7][5+target]-1) % 16
    if width < WIDTHS[phase] or z % (1 << WIDTHS[phase]) != PHASES[phase]:
        raise AssertionError("landing")
    return first, last


@dataclass(frozen=True)
class Run:
    engine: str
    flips: tuple
    initial: str
    second: str
    heads: str
    queues: tuple
    empty: str


def replay(pair, target=None, *, backend="auto", right="0", future=""):
    """Run Rule 30 from the two adjacent input sites, without reloading the row.

    If a comparison target is supplied, apply the minimum required toggles of
    the two-step policy. Samples on an edit tick precede that tick's edit.
    """
    value = _value(pair)
    if target is None:
        target = value
    flips = changes(value, target)
    x = board(pair, 23, right=right, future=future, backend=backend)
    windows = [(t, j, 2) for t, j in (EARLY, PAIR, AGAIN)]
    windows += [(t, j-7, 8) for t, j in READS]
    windows += [(*OUTPUT, 1)]
    if future:
        windows.append((391030, -len(future), len(future)))
    engine, data = sample(x, windows, backend, flips=flips)
    if future and data[-1] != future:
        raise AssertionError("western continuation changed")
    if data[:2] != [RESULTS[value]]*2:
        raise AssertionError(("first sum", data[:2]))
    second = data[2]
    if (AGAIN[0], AGAIN[1]+1) in flips:
        if second[1] != "0":
            raise AssertionError("unexpected high carry")
        second = second[0]+"1"
    if second != RESULTS[target]:
        raise AssertionError(("second sum", second))
    heads = data[3][7]+data[4][7]
    queues = tuple(dictionary(k)[packet] for k, packet in enumerate(data[3:6], 7))
    q = WORDS[target]
    for n, actual in enumerate(queues, 17):
        if q != actual or q[0] != data[n-14][7]:
            raise AssertionError(("Bobbin", n, q, actual))
        q = tick(q, n)
    if heads != RESULTS[target] or data[6] != heads[1]:
        raise AssertionError(("branches", heads, data[6]))
    return Run(engine, flips, data[1], second, heads, queues, data[6])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=PAIRS, nargs="?")
    parser.add_argument("--target", type=int, choices=range(3))
    opts = parser.parse_args()
    for case in (opts.pair,) if opts.pair else PAIRS:
        print(case, replay(case, opts.target), flush=True)
