"""One fixed Rule 30 column with an unbounded external temporal decoder.

The replay is for small literal Queue instances. It runs the stationary
column on ordinary light cones. The reader separately reconstructs the
embedded word and computes polarities by evolving truncated rays.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.compass.tally.compass_tally import Board, calibration, evolve
from research.general.rule30.rule30 import Program, Row, binary, compile_trace


def seed(word, header="0"):
    """Both tails blank, final high at site minus the input length."""
    literal = "10"+binary(word)+binary(header)+"1"
    return Row(literal, 1-len(literal)-len(word))


def trace(row, ticks):
    return "".join(str(b) for b, in row.cone(0, 0, ticks))


def polarity(history, t):
    """Mask for ray len(history) at t. Excludes the current reading.

    Decode x(0)..x(1-d) from the d earlier bits and set x(-d) to zero.
    A change at -d flips the requested bit and the crossing bit together.
    """
    if t < 0:
        raise ValueError("negative time")
    x = int("0"+compile_trace(history).data[::-1], 2) << 1
    return (evolve(x, t) ^ evolve(x, len(history))) & 1


def load(history, header="0"):
    """Return the word once the entire initial literal has passed."""
    n = binary(history).find("1")
    shift = 2*n+len(binary(header))+2
    if n == -1 or len(history) <= shift:
        return None
    start = len(history)-1-shift
    return compile_trace(history).data[start+2:start+2+n]


@dataclass(frozen=True)
class Reading:
    command: int
    kind: str
    crossing: int
    target: int
    mask: int
    raw: int

    @property
    def value(self):
        return self.raw ^ self.mask


def observe(program, samples, header="0", commands=3):
    """Recover head and empty contacts from the column in time order.

    The table and header are fixed. The input and its size are unknown.
    Only the requested number of commands and the available samples bound
    this replay. The period reduction uses the literal board invariant.
    """
    samples = binary(samples)
    if commands < 0:
        raise ValueError("negative command count")
    for d in range(len(samples)):
        word = load(samples[:d], header)
        if word is not None:
            break
    else:
        return
    shift = 2*len(word)+len(header)+2
    board = Board(0, "0"+word+header)
    elapsed, extent = 1+body(word), 3*len(word)
    for n in range(commands):
        unit = 1 << (3*n)
        for rank, kind in ((3*n+1, "head"), (3*n+2, "empty")):
            offset = board.distance(rank)
            d = shift+offset
            if d >= len(samples):
                return
            delay = 3*unit
            if kind == "empty" and calibration(board.header, offset, 1+2*board.P*unit):
                delay = unit
            target = 1+board.P*(elapsed+delay)
            reduced = 1+board.P*((elapsed+delay) % (2 << rank))
            mask = polarity(samples[:d], reduced)
            reading = Reading(n, kind, d, target, mask, int(samples[d]))
            yield reading
            if kind == "head":
                high = reading.value
            else:
                empty = reading.value
        if empty:
            elapsed += 7*unit
            extent += 3
        else:
            added = program.rules[n % len(program.rules)] if high else ""
            elapsed += unit*(1 if high else 3)+(body(added) << extent)
            extent += 3*len(added)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--word", default="1")
    ap.add_argument("--rules", nargs="+", default=["01", ""])
    ap.add_argument("--ticks", type=int, default=80)
    ap.add_argument("--commands", type=int, default=3)
    args = ap.parse_args()
    program = Program(tuple(args.rules))
    row = seed(args.word)
    samples = trace(row, args.ticks)
    print("literal", row.data, "start", row.start)
    print("site 0", samples)
    print("step kind  crossing target mask raw decoded")
    for r in observe(program, samples, commands=args.commands):
        print(f"{r.command:4} {r.kind:5} {r.crossing:8} {r.target:6} {r.mask:4} {r.raw:3} {r.value:7}")


if __name__ == "__main__":
    main()
