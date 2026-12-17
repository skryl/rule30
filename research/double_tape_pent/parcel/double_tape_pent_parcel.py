"""Pack raw Barrington pins into 12-literal passes and read every stage verdict."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape_pent.overview.double_tape_pent import Loop
from research.double_tape_pent.tempo.double_tape_pent_tempo import Mixed, patch
from research.general.orbits.orbits import sample
from research.two.barrington.two_barrington import script
from research.two_feedback.five.two_feedback_five import SLOTS
from research.two.five_maps.two_five_maps import CODES
from research.two_reach.first.two_reach_first import batch, global_issue, global_script, issue, term


def block(bits):
    """A full block costs 38 commands. Any shorter block costs 35."""
    bits = tuple(bits)
    if len(bits) > 12 or any(bit not in (0, 1) for bit in bits):
        raise ValueError("expected at most twelve bits")
    queries = tuple(c for bit in bits for c in SLOTS[bit])
    t = (38 if len(bits) == 12 else 35) - len(queries)
    triples = (42-t) % 5
    return Loop(queries + (CODES[3], CODES[1])*triples + (CODES[1],)*(t-2*triples))


def local(table, pc, x, y, horizon):
    """One word per horizon of the fixed-size, fixed-entry two-counter compiler."""
    if not 0 <= pc < len(table) or horizon < 0:
        raise ValueError("invalid start or horizon")
    for h in range(horizon+1):
        pins = (p for checks in batch(len(table), pc, h) for p in script(term(checks), cycle=2))
        yield issue(pins, table, x, y)


def global_stage(table, pc, x, y, stage):
    """One universal interleaved stage with the direct-request cycle."""
    return global_issue(global_script(stage, cycle=2), table, pc, x, y)


@dataclass(frozen=True)
class Parcel:
    installation: Mixed
    coordinates: tuple[tuple[tuple[int, int], ...], ...]

    def pins(self, *, backend="auto"):
        windows = [(t, j, 1) for stage in self.coordinates for t, j in stage]
        data = iter(sample(self.installation.row, windows, backend)[1] if windows else ())
        return tuple(tuple(int(next(data)) for _ in stage) for stage in self.coordinates)

    def events(self, *, flips=(), through=None):
        return self.installation.detect(35, through=through, flips=flips)

    def hits(self, *, flips=(), through=None):
        return [t for t, label in self.events(flips=flips, through=through) if label == 0]


def install(stages, wanted=True, *, backend="auto"):
    if wanted not in (False, True):
        raise ValueError("expected a Boolean request")
    program, coordinates = [], []
    time = 0
    for word in stages:
        bits = tuple(word)
        coordinates.append(tuple((time+8610*(i//12)+533+39*(i%12), -249-18*(i%12))
                                 for i in range(len(bits))))
        for i in range(0, len(bits)+1, 12):
            op = block(bits[i:i+12])
            program.append(op)
            time += op.period
    return Parcel(patch(program, 4 if wanted else 0, backend=backend), tuple(coordinates))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", default=["00000", "00101", "111111111111"])
    parser.add_argument("--false", action="store_false", dest="wanted")
    parser.add_argument("--dec-x", type=int, metavar="X",
                        help="run two stages for decX then halt, with initial X")
    args = parser.parse_args()
    if args.dec_x is None:
        stages = tuple(tuple(map(int, w)) for w in args.words)
    else:
        from research.double.live_grid.double_live_grid import Instruction

        if args.dec_x < 0:
            parser.error("X must be nonnegative")
        p = (Instruction("decX", 0, 1), Instruction("halt"))
        stages = tuple(local(p, 0, args.dec_x, 0, 1))
    part = install(stages, args.wanted)
    print("Patch length", len(part.installation.row.data))
    if part.pins() != stages:
        raise AssertionError("an issued literal disagrees with its physical pin")
    print("Verified literal counts", tuple(map(len, stages)))
    print("Stage reports", part.events())
