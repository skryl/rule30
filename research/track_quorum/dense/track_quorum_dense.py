"""Stationary sampling obstructions on the unshifted Queue.

The source checks use the eight raw appendants. The physical checks
use a small table, since the header period is exponential in its width.
No small table is used in the Lean statements about Fixed and Twin.
"""

from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.rule30.rule30 import Program, binary, words
from research.track.signal.track_signal import table


def extend(prefix):
    """Place a high at a multiple of four and end two places later."""
    return binary(prefix) + "0" * (-len(prefix) % 4) + "10"


def marked(phase, tape):
    """The invariant in Dense.Seed, for an arbitrary current state."""
    return (phase+len(tape)) % 4 == 2 and any(
        b == "1" and (phase+i) % 4 < 2 for i, b in enumerate(tape)
    )


def lineage(payload, prefix, steps):
    """Follow an actual high, choosing a child whenever it reaches front."""
    if steps < 0:
        raise ValueError("negative number of steps")
    program = Program(tuple(table(payload)))
    seed = extend(prefix)
    index = len(seed)-2
    generations = 0
    for tick, (phase, tape) in enumerate(program.states(seed, steps)):
        assert (phase+len(tape)) % 4 == 2
        assert tape[index] == "1" and (phase+index) % 4 < 2
        if tick == steps:
            return generations
        if index:
            index -= 1
        else:
            rule = program.rules[phase]
            index = len(tape)-1+rule.index("1")
            generations += 1
    raise AssertionError("early halt")


class Columns:
    """Move the fixed header once, retaining only the requested window."""

    def __init__(self, program, size):
        if size not in range(5):
            raise ValueError("use a maximum prefix length between 0 and 4")
        board = Board(0, header(program))
        self.taps = board.offsets(3*size+3)
        self.window = self.taps[-1]
        self.rows = {}
        x = int(board.header[::-1], 2) << self.window
        prior = 0
        dates = sorted((board.P*launch(0, w)+1, w) for w in words(size))
        for date, word in dates:
            x = evolve(x, date-prior)
            self.rows[word] = x
            prior = date

    def sample(self, word, t, site=0):
        if t < 0 or t-site > self.window:
            raise ValueError("outside retained physical cone")
        return (evolve(self.rows[word], t) >> (self.window+site-t)) & 1

    def branch(self, word, j, tick=None):
        d = self.taps[3*j+1]
        t = d if tick is None else tick
        return self.sample(word, t, t-d)

    def realize(self, target, time=None):
        prefix = ""
        for j, b in enumerate(binary(target)):
            t = None if time is None else time(j)
            prefix += str(self.branch(prefix, j, t) ^ int(b))
        return prefix

    def history(self, word, end):
        return tuple(self.sample(word, t) for t in range(end+1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=3, choices=range(5))
    parser.add_argument("--payload", default="101")
    args = parser.parse_args()
    for w in words(args.size):
        lineage(args.payload, w, 128)
    print(f"Every prefix through length {args.size} kept a high for 128 steps")
    cols = Columns(Program(("0",)), args.size)
    for n in range(args.size+1):
        t = cols.taps[3*n]
        seen = {cols.history(w, t) for w in cols.rows}
        assert len(seen) == 2**(n+1)-1
        print(f"{n} letters through tick {t}, {len(seen)} distinct stationary histories")
    for want in words(args.size):
        if len(want) == args.size:
            seed = cols.realize(want)
            got = "".join(str(cols.branch(seed, j)) for j in range(len(seed)))
            assert got == want
            print(f"Queue {seed!r} gives branch observations {got!r}")


if __name__ == "__main__":
    main()
