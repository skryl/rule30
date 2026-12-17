"""Comma-free marked cyclic tag compiler and a compact physical response replay.

The replay begins each comparison at a qualified post-write row of the
same compact Rule 30 orbit. It tests a response, not a halt detector.
"""
from dataclasses import dataclass
from itertools import combinations, product

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

FLAG = "1110"
PACKETS = ("0010", "0011", FLAG)


def encode(word):
    return "".join("001"+b for b in binary(word))


def target(source):
    rules = []
    for phase, word in enumerate(source.program.rules):
        data = FLAG if phase == source.mark else encode(word)
        rules.extend((FLAG, FLAG, "", data))
    return Target(Program(tuple(rules)), 4*source.mark+3, 4*source.padding)


def comma_free(codes):
    """Exclude every misaligned length-n window in pairs of length-n codes."""
    n = len(codes[0])
    if not n or any(len(w) != n for w in codes):
        raise ValueError("need one positive packet width")
    return all((x+y)[i:i+n] not in codes
               for x, y in product(codes, repeat=2) for i in range(1, n))


def triples(n):
    words = ("".join(v) for v in product("01", repeat=n))
    return filter(comma_free, combinations(words, 3))


@dataclass(frozen=True)
class Branch:
    word: str
    start: int
    strip: str
    pair: str
    history: str


def replay(backend="auto"):
    """Sample the empty survivor at address zero on Board(0).

    The seed is 11 with zero exteriors. Only the four post-write rows
    are chosen, with no interventions. Return a causal strip for
    independent replay of the column and separate veto experiments.
    """
    board = Board(0)
    tap = -board.distance(1)
    distance = -2-tap
    ticks = board.P+(distance+1)//2
    column = tap+ticks
    requests = []
    for word in ("", *PACKETS):
        start = 1+board.P*launch(0, word)
        site = start+column
        windows = [(start, start+tap, 2*ticks+1),
                   (start+board.P+distance//2, site-1, 2)]
        windows += [(start+t, site, 1) for t in range(ticks+1)]
        requests.append((word, start, windows))
    windows = sorted({win for _, _, ws in requests for win in ws})
    mode, bits = sample(Row(board.header), windows, backend)
    values = dict(zip(windows, bits, strict=True))
    results = []
    for word, start, (strip, pair, *history) in requests:
        results.append(Branch(word, start, values[strip], values[pair],
                              "".join(map(values.__getitem__, history))))
    return mode, column, results


if __name__ == "__main__":
    print("comma-free packet triples at widths 1 to 4",
          [len(list(triples(n))) for n in range(1, 5)])
    backend, column, rows = replay()
    print(backend, "relative column", column)
    print("word start pair column")
    for row in rows:
        print(row.word or "empty", row.start, row.pair, row.history)
