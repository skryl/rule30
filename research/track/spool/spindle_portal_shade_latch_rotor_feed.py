"""Feed an eight-state computation into independent four-state instructions.

The source is a single finite patch between fixed periodic tails. A
literal strip of MINUS records separates the two programs. No answer or
intermediate state is needed to prepare the instructions. The external
reader samples both computations in one accelerated Rule 30 replay.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twin_quartet import decode
from research.bobbin.relay.bobbin_relay_rail_twin_quartet_binary import (
    PINS, SPAN, TICKS, initial,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_drive import Drive, install


@dataclass(frozen=True)
class Feed:
    row: Row
    source: Drive
    blocks: int

    @property
    def start(self):
        return self.source.ray+713*self.blocks

    def port(self, j):
        if j < 0:
            raise ValueError("expected a nonnegative instruction index")
        tick = self.source.tick+495*self.blocks+887
        return tick+TICKS*j, self.start+1201+SPAN*j

    def pins(self, j):
        return tuple(-self.port(j)[1]-i for i in PINS)


def connect(data, flag, code, mask, second, program, period="0"):
    d = install(data, flag, code, mask)
    # Keep one full synchronization record beyond the normal drive cut.
    blocks = (d.tick+119)//120+1
    source = d.row.left[::-1]+d.row.data
    assert len(source) == d.ray+713*blocks
    q = initial(program, 0, second, period)
    # The first 22 rays of the stand-alone loader contribute its initial
    # marker and a four-tick delay. The live source already supplies both.
    body = q.data[:-22]+source
    return Feed(Row(body, 1-len(body), q.left, "0"), d, blocks)


def observe(feed, count, *, backend="auto"):
    if count < 0:
        raise ValueError("expected a nonnegative count")
    # Read all ports long enough to see the marker even at the maximum
    # possible upper count. The reader has no effect on the computation.
    grid = [[(t+k, t+k-n+1, 2) for k in range(28+15*feed.blocks)]
            for t, n in (feed.port(j) for j in range(count+1))]
    windows = sorted({q for group in grid for q in group})
    header = [*feed.source.header, (*feed.source.decision, 1)]
    engine, samples = sample(feed.row, header+windows, backend)
    i = len(header)
    trits = {q: "2" if a == "1" else b
             for q, (a, b) in zip(windows, samples[i:], strict=True)}
    labels = [decode("".join(trits[q] for q in group)) for group in grid]
    return engine, tuple(map(state, samples[:i-1])), int(samples[i-1]), labels


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("data")
    cli.add_argument("flag", type=int, choices=(0, 1))
    cli.add_argument("code")
    cli.add_argument("mask", type=lambda s: int(s, 0))
    cli.add_argument("program")
    cli.add_argument("--second", type=int, choices=(0, 1), default=0)
    cli.add_argument("--tables", action="store_true")
    cli.add_argument("--period", default="10")
    cli.add_argument("--rounds", type=int, default=2)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.rounds < 0:
        cli.error("expected a nonnegative number of rounds")
    code = "".join(map(compile_map, args.code.split(","))) if args.tables else args.code
    f = connect(args.data, args.flag, code, args.mask, args.second, args.program, args.period)
    n = len(args.program)+args.rounds*len(args.period)
    engine, states, decision, labels = observe(f, n, backend=args.backend)
    print(engine, "rotor states", *states, "decision", decision)
    print("buffer", f.blocks, "first instruction sites", *f.pins(0))
    print("count and label", *labels)


if __name__ == "__main__":
    main()
