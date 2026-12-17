"""A twelve-tick gate result sets a stationary Seam writer's live phase."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.shelf.forward_loom_braid_shelf import evaluate, record
from research.forward_loom.probe.forward_loom_probe import weave
from research.forward_loom.rejoin.forward_loom_rejoin import lead
from research.forward_loom.seam.forward_loom_seam import commands, source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch.program.watch_program import WALL, plan

MASK = (716319936, 715191426, 715881341, 716318478, 717814563, 695603613, 713355291,
        714570370, 714397870, 714396258, 713652595, 715414611, 714701152, 721215983,
        715678318, 715678313)
SIDE = (69665, 262409, 0, 65569, 262144, 18944, 2099332, 9, 132097, 2229264,
        1048580, 32, 2097288, 2048, 67841, 67842)
PIN = 65085


@lru_cache(maxsize=32)
def west(op, suffix):
    if op not in range(16):
        raise ValueError("opcode outside 0 through 15")
    seq = []
    for k in range(30):
        seq += [((MASK[op] >> k) & 1, (SIDE[op] >> k) & 1), (1, 0)]
    seq += [(c, 0) for c in plan(commands(binary(suffix)))]
    size = 31*(len(seq)//2)
    return "".join(map(str, weave(seq, size, WALL*(size//155))[::-1]))


def seed(op, a, b, suffix):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("non-bit operand")
    prefix = west(op, suffix)
    return Row(prefix+record(op, a, b, PIN >> op & 1), 1-len(prefix),
               left="".join(map(str, WALL)))


@dataclass(frozen=True)
class Trace:
    backend: str
    output: int
    held: int
    phase: int
    writes: int
    mark: int | None
    gap: int | None
    miss: int | None


def replay(op, a, b, suffix, *, flip=False, backend="auto"):
    row = seed(op, a, b, suffix)
    limit = 60+20*(len(suffix)+1)+64
    windows = [(t, 0, 32 if t == 0 else 22 if t == 12 else 14) for t in range(limit+1)]
    name, cells = sample(row, windows, backend=backend, flip=(12, 21) if flip else None)
    output = int(cells[12][21])
    if output != evaluate(op, a, b):
        raise AssertionError("gate output")
    held = output ^ int(flip)
    miss = next((t for t in range(1, limit+1, 2) if cells[t][0] == "0"), None)
    gap = next((t for t in range(limit) if cells[t][0] == cells[t+1][0] == "0"), None)

    # Independent source comparison after all physical samples are recorded.
    slots, marked, _ = source(lead(held)+suffix)
    remaining = slots[63:]
    writes = 0
    for k, slot in enumerate(remaining):
        t = 60+20*k
        phase = slot.phase//2
        bit = int(bool(slot.incoming))
        if cells[t+4][:3] != f"{bit}0{phase}" or int(cells[t+5][1]) != (phase ^ bit):
            raise AssertionError(("contact", k))
        if slot.emitted == "0001":
            if cells[t+20][:4] != "0001":
                raise AssertionError(("write", k))
            writes += 1
        elif slot.emitted == "11" and cells[t+20][3:5] != "11":
            raise AssertionError(("issue", k))
    expected = None if marked is None else 60+20*len(remaining)
    if gap != expected or miss != (None if expected is None else expected+1):
        raise AssertionError(("timing", gap, expected))
    return Trace(name, output, held, int(cells[64][2]), writes, marked, gap, miss)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("suffix", nargs="?", default="0000111")
    p.add_argument("--opcode", type=int, default=7)
    p.add_argument("--a", type=int, default=1)
    p.add_argument("--b", type=int, default=1)
    args = p.parse_args()
    for flip in (False, True):
        trace = replay(args.opcode, args.a, args.b, args.suffix, flip=flip)
        print("flip at (12, 21)" if flip else "ordinary", trace)


if __name__ == "__main__":
    main()
