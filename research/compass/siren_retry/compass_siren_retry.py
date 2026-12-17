"""Exact dates of authenticated Siren offers. No evolution of an enormous cone.

Each input denotes a marked cyclic tag program and a word. For the CLI
the sole phase is marked. Input 1 creates one flag, then 2, 3, ... .
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.siren.compass_siren import FLAG, encode, target
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program

SWEEP = 455
EXAMPLE = Target(Program(("",)), 0)


@dataclass(frozen=True)
class Sender:
    scale: int
    initial: int

    @classmethod
    def setup(cls, program, word):
        p = Board(0, header(target(program).program)).P
        return cls(p, p * launch(0, encode(word)))

    def read(self, m, payload):
        """First clearance of tap 3m+4 at an aligned generated flag."""
        if m < 0 or m % 4 or payload % 4096 != body(FLAG):
            raise ValueError("need a complete flag at an aligned visit")
        return self.scale * ((payload + 12) << (3 * m)) - self.initial


def block(sender, m, copies, rest="", skip=0, count=SWEEP):
    """Advance by one complete copy at a time using exact launch ages.

    The start is a supplied aligned visit with copies flags followed by
    rest. This function does not authenticate that starting visit.
    """
    if (m < 0 or m % 4 or len(rest) % 4 or min(skip, count) < 0
            or skip + count > copies):
        raise ValueError("the requested interval must fit inside the train")
    packet = body(FLAG)
    # Put the skipped pairs of newly written flags behind the residual tape.
    def chain(n):
        return packet * (((1 << (12 * n)) - 1) // 4095)

    width = 12 * (copies + skip) + 3 * len(rest)
    tail = body(rest) + (chain(2 * skip) << (3 * len(rest)))
    data = chain(copies - skip) + (tail << (12 * (copies - skip)))
    for i in range(skip, skip + count):
        yield sender.read(m + 4 * i, data)
        width += 12
        data = (data >> 12) + (chain(2) << (width - 24))


def example(skip=0, count=SWEEP):
    """Start the marked singleton example where a full block is available."""
    if min(skip, count) < 0:
        raise ValueError("negative number of attempts")
    n = max(count + skip, 1)
    return 4 * n, list(block(Sender.setup(EXAMPLE, "1"), 4 * n, n,
                            skip=skip, count=count))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--skip", type=int, default=0, help="earlier copies to discard")
    cli.add_argument("--phase", type=int, default=0, help="desired ordinary tick residue")
    args = cli.parse_args()
    if args.skip < 0:
        cli.error("--skip must be nonnegative")
    m, times = example(args.skip)
    phases = [t % SWEEP for t in times]
    i = phases.index(args.phase % SWEEP)
    print(f"first aligned visit of block {m}, skipped {args.skip} complete copies")
    print(f"{len(set(phases))} distinct phases modulo {SWEEP}, "
          f"step {(phases[1] - phases[0]) % SWEEP}")
    print(f"phase {phases[i]} at copy index {i + args.skip}, "
          f"visit {m + 4*(args.skip+i)}, physical time has {times[i].bit_length()} bits")
    print(f"also seen modulo 11 on this block: {sorted({t % 11 for t in times})}")


if __name__ == "__main__":
    main()
