"""Replay a generated singleton and two counterfactuals in Rule 30.

The row is selected by length and a single copied operand. The source
run audits the measurements only after the physical evolution. Early
checks cover phase-zero heads. Every queue is sampled literally on the
late quiet cycle and through the modified suffix of an emitted pair.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.flare_cut.compass_queue_flare_cut import board, trial
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(("10", "11", "", "01", "", "0"))
OFFSETS = (24, 39, 584, 590, 592, 595)


def natural(i):
    if type(i) is not int or i < 0:
        raise ValueError("expected a natural number")
    return i


@dataclass(frozen=True)
class Shape:
    depth: int = 0
    pairs: int = 11
    rounds: int = 7
    live: int = 3
    stop: int = 9

    def wider(self):
        return Shape(self.depth+1, 3*(self.pairs-1), self.rounds+self.pairs-1,
                     3*(self.live-1), 3*(self.stop-1))

    @property
    def cell(self):
        return 22+286*self.rounds


def shape(d):
    a = Shape()
    for _ in range(natural(d)):
        a = a.wider()
    return a


def by_length(length):
    """The total Lean encoding uses depth zero for other lengths."""
    a = Shape()
    while 2*a.pairs < natural(length):
        a = a.wider()
    return a if 2*a.pairs == length else Shape()


def tape(d, live=True):
    g = shape(d)
    if type(live) is not bool:
        raise ValueError("supply a Boolean branch")
    i = g.live if live else g.stop
    return "10"*i+"11"+"10"*(g.pairs-1-i)


def stamp(j):
    return 572*(natural(j)//6)+OFFSETS[j % 6]


def install(word):
    """One original bit controls a single cell of the ordinary Cut board."""
    g = by_length(len(binary(word)))
    i = 2*g.live+1
    b = word[i] if i < len(word) else "0"
    return board("001"+b+"01"+"101"*(g.rounds-3)+"1")


@dataclass(frozen=True)
class Read:
    command: int
    tick: int
    queue: str
    observed: str
    raw: str


@dataclass(frozen=True)
class Trace:
    column: str
    lost: int | None
    emptied: int | None
    checks: tuple[Read, ...]
    edits: tuple[tuple[int, int], ...]


def replay(word, *, damage=None, rescue=False, through=None, backend="auto"):
    """Damage the last output bit of late round k, or rescue a low singleton.

    Flips apply *after* the physical sample at that tick. Each Read gives
    the pre-flip strip and the observed bits including any change. After
    rescue only the receiver is certified, so the tape audit ends there.
    """
    g = by_length(len(binary(word)))
    live = word == tape(g.depth)
    if not live and word != tape(g.depth, False):
        raise ValueError("outside the two-branch source family")
    edits = []
    k = g.rounds
    if damage is not None:
        if not live or natural(damage) < k:
            raise ValueError("damage requires a continuing round after the singleton")
        k = damage+1
        edits.append((stamp(6*k-2), 12))
    if rescue:
        if live and damage is None:
            raise ValueError("a rescue requires a low singleton")
        edits.append((trial(k), 10))
    if through is None:
        through = stamp(6*(k+2)+1)+11
    if natural(through) < stamp(6*k+1):
        raise ValueError("scan must reach the candidate loss")

    row = install(word)
    windows = ((t, 2, 11) for t in range(through+1))
    _, rows = sample(row, windows, backend, flips=edits)
    column = "".join(s[0] for s in rows)
    lost = first_break(column)
    pair = column.find("00")
    if (None if pair < 0 else pair+1) != lost:
        raise AssertionError("first 00 and missing high disagree")

    q, checks, empty = word, [], None
    command = 0
    while stamp(command) <= through:
        t = stamp(command)
        if not q:
            empty = command
            break
        raw = rows[t][8:11]
        strip = list(raw)
        for tick, site in edits:
            if tick == t:
                pos = site-10
                if strip[pos] != q[pos]:
                    raise AssertionError("pre-edit pin disagrees with the queue")
                strip[pos] = str(1-int(strip[pos]))
                q = q[:pos]+strip[pos]+q[pos+1:]
        width = len(q) if command >= 6*g.rounds else int(command % 6 == 0)
        if width:
            observed = "".join(strip[:width])
            if observed != q[:width]:
                raise AssertionError((command, q, observed))
            checks.append(Read(command, t, q, observed, raw))
        if rescue and command == 6*k:
            break
        _, (_, q) = PROGRAM.states(q, 1, command % 6)
        command += 1

    if lost != (None if empty is None else stamp(empty)):
        raise AssertionError("source and physical detector disagree")
    return Trace(column, lost, empty, tuple(checks), tuple(edits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("--stop", action="store_true", help="use the terminating input")
    parser.add_argument("--damage", type=int, metavar="K", help="edit an emitted pair")
    parser.add_argument("--rescue", action="store_true", help="toggle the low singleton")
    parser.add_argument("--through", type=int, help="last physical tick to scan")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    src = tape(args.depth, not args.stop)
    g = shape(args.depth)
    r = replay(src, damage=args.damage, rescue=args.rescue,
               through=args.through, backend=args.backend)
    print(f"input length {len(src)}, operand site {g.cell}, singleton round {g.rounds}")
    print(f"edits {r.edits}, first empty command {r.emptied}, first loss {r.lost}")
    print(f"{len(r.column)} ordinary ticks, {len(r.checks)} clocked readings")
    for c in r.checks[-9:]:
        print(f"command {c.command} at {c.tick}, observed {c.observed}, raw 10..12 {c.raw}")


if __name__ == "__main__":
    main()
