"""Two turns per literal for bounded two-counter halting."""
from argparse import ArgumentParser

from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import read
from research.two.five_maps.two_five_maps import tests, physical
from research.two_reach.pool.two_reach_pool import clauses


def script(table, state, h, *, compact=True):
    layout = clauses(len(table), state.pc, h, compact)
    return tuple(tests(tuple(read(table, state.x, state.y, a) for a in u) for u in layout))


def replay(table, state, h, *, compact=True, flip=None):
    return physical(script(table, state, h, compact=compact), 4, flip=flip)


def deadline(length):
    return 13*2049*(2*length+106)+4


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--uncompressed", action="store_true")
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    s = State(0, args.x, 0)
    w = script(table, s, args.h, compact=not args.uncompressed)
    r = physical(w, 4, flip=args.flip)
    print(f"{len(w)} literal tests, {26*len(w)} execution ticks before readout")
    print(f"first winning state after {r.states.index(0) if 0 in r.states else 'no'} test(s)")
    print(f"checked compact date {r.date}, hits {r.hits}, uniform date {deadline(len(w))}")
