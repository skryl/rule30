"""Read all 16 gates between a selected bit and each word operand.

A record contains a header p, complementary pairs q,!q, and a closing
!p. Every record is balanced. The observation clock starts at the first
of two stationary reply words. No probe is used to change a normal run.
"""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_fan as fan
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


# Probe order is the four-bit truth table, low to high in argument
# order (1,1), (0,1), (1,0), (0,0). Both arguments are physical bits.
PROBES = ((43, 64), (46, 63), (43, 62), (45, 62),
          (47, 61), (44, 60), (43, 60), (48, 60),
          (43, 61), (45, 59), (45, 60), (49, 63),
          (44, 62), (50, 61), (49, 61), (43, 63))


class Result(NamedTuple):
    engine: str
    tick: int
    index: int
    header: int
    operands: str
    tables: tuple


def record(word):
    """Use only copies and complements of individual input bits."""
    if not binary(word):
        raise ValueError("a record needs a header")
    return word[0]+"".join(b+"10"[int(b)] for b in word[1:])+"10"[int(word[0])]


def sizes(n):
    """Number of uses, final pads, launch time and translation."""
    if n < 1:
        raise ValueError("need a positive record length")
    r = 75*n
    pads = (6*(52-(17+4*r) % 29)) % 29
    boot = 2181+344*r+488*pads
    return r, pads, boot, 3037+481*r+715*pads-boot


@cache
def selector(n, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected selector bits")
    r, pads, boot, shift = sizes(n)
    code = (fan.PAD*2 + fan.FAN[a] + route.GATE[b] + pair.USE*r
            + pair.RELEASE + fan.PAD*pads)
    word = pair.field(code, 23)
    assert len(word) == boot+shift and code.count("0") % 29 == 0
    return word


def board(bits, a, b, words, fire=True):
    """The encoder does not count high inputs or evaluate the selector."""
    m = len(binary(bits))
    if len(words) < 2*(m+1):
        raise ValueError("each input weight needs two words")
    n = len(words[0])
    if any(len(w) != n for w in words):
        raise ValueError("all words must have the same length")
    shift = sizes(n)[3]
    # Each of the 46m dummy records is a valid all-zero word.
    cells = record("0"*n)*(46*m) + "".join(map(record, words))
    table = "".join(fan.cell(int(bit)) for bit in reversed(cells))
    west = table+selector(n, a, b)
    slots = "1"*(34*n*m) + bits*(150*n) + "0"*(19*n*m)
    east = pair.counter.board(slots, fire)
    return Row(west+east.data, shift-1-len(west), fan.cell(1)[::-1], east.right)


def probes(t, i):
    """All probes are functions only of first reply time and operand index."""
    for age, ray in PROBES:
        yield (t+2596+5307*i+age, -1552-2175*i+age-ray, 1)


def observe(bits, a, b, words, *, edit=False, backend="auto"):
    """Compare independently evolved physical cells with every truth table.

    The optional edit is at the header after its first observation. It
    uses the same row and never edits any operand.
    """
    words = tuple(words)
    row = board(bits, a, b, words)
    n = len(words[0])
    boot = sizes(n)[2]
    bound = boot+fan.TICK+fan.WIDTH*2*n*(48*len(bits)+1)
    hits = []
    for bit, pattern in enumerate(fan.FIRST):
        engine, t = first(row, pattern, bound, backend, site=fan.SITE)
        if t is not None:
            hits.append((t, bit))
    if not hits:
        raise AssertionError("no reply")
    tick, p = min(hits)
    index = 2*bits.count("1") + ((1-a) & b)
    expected = boot+fan.TICK+fan.WIDTH*2*n*(46*len(bits)+index)
    if tick != expected or p != int(words[index][0]):
        raise AssertionError(("first answer", tick, p, expected, index))
    changes = [(tick, fan.PIN)] if edit else []
    steps = [list(probes(tick, i)) for i in range(n-1)]
    windows = sorted([(tick, fan.PIN, 1), (tick+445, -606, 1)]
                     + [key for step in steps for key in step])
    engine, values = sample(row, windows, backend, flips=changes)
    table = dict(zip(windows, values))
    live = p ^ int(edit)
    if values[:2] != [str(p), str(1-live)]:
        raise AssertionError(("header or contact", values[:2]))
    operands = words[index][1:]
    batch = []
    for i, (step, q) in enumerate(zip(steps, operands)):
        raw = "".join(table[key] for key in step)
        column = 1-live + 2*(1-int(q))
        expected = "".join(str((op >> column) & 1) for op in range(16))
        if raw != expected:
            raise AssertionError(("wrong panel", i, raw, expected))
        batch.append(raw)
    return Result(engine, tick, index, p, operands, tuple(batch))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("words", nargs="+")
    parser.add_argument("--edit", action="store_true", help="invert the observed header at first contact")
    args = parser.parse_args()
    print(observe(args.bits, args.a, args.b, args.words, edit=args.edit))
