"""Observe an overwritten gate result return to its own site and reach a writer."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.probe.forward_loom_probe import weave
from research.forward_loom.rejoin.forward_loom_rejoin import lead
from research.forward_loom.seam.forward_loom_seam import commands, source
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch.program.watch_program import WALL, plan

MASK = 0xAC1E31DD11F5
SIDE = 0x8080000800
PANEL = 0x1A1A0156B623
TURN = 120


@lru_cache(maxsize=16)
def west(suffix):
    seq = [(1, 0)]*24
    for i in range(48):
        seq.extend((((MASK >> i) & 1, (SIDE >> i) & 1), (1, 0)))
    seq += [(c, 0) for c in plan(commands(binary(suffix)))]
    size = 31*(len(seq)//2)
    return "".join(map(str, weave(seq, size, WALL*(size//155))[::-1]))


def seed(a, b, s, suffix):
    if any(x not in (0, 1) for x in (a, b, s)):
        raise ValueError("supply three bits")
    prefix = west(suffix)
    x = PANEL | (s << 2) | ((18+b+256*a+(9 << 9)) << 46)
    return Row(prefix+word(x, 59), 1-len(prefix), left="".join(map(str, WALL)))


@dataclass(frozen=True)
class Trace:
    backend: str
    result: int
    column45: str
    returned: int
    live_register: int
    live_pin: int
    selected: int
    phase: int
    writes: int
    mark: int | None
    gap: int | None
    miss: int | None


def replay(a, b, s, suffix, *, early=False, late=False, pin=False, backend="auto"):
    """No row changes after startup unless explicitly requested by a diagnostic flag."""
    row = seed(a, b, s, suffix)
    edits = [p for p, enabled in [((12, 45), early), ((24, 45), late), ((24, 27), pin)]
             if enabled]
    limit = TURN+20*(len(suffix)+1)+64
    windows = [(t, 0, 60 if t == 0 else 46 if t <= 24 else 14) for t in range(limit+1)]
    name, cells = sample(row, windows, backend=backend, flips=edits)
    if cells[0][25:56] != word(1710593, 22)+word(18+b+256*a, 9):
        raise AssertionError("first gate")
    result = int(cells[12][45])
    if result != (1-a) & b:
        raise AssertionError("first result")
    if cells[12][15:46] != word(791813 ^ s, 22)+word(18+256*result, 9):
        raise AssertionError("clear gate")
    # sample() observes before an edit at that same instant.
    held = result ^ int(early)
    column = str(held)+"".join(cells[t][45] for t in range(13, 25))
    if column != ("1100010100001" if held else "0110000011010"):
        raise AssertionError(("site 45", column, held))
    if cells[24][27:36] != word(274+s, 9):
        raise AssertionError("moving register did not reset")
    returned = int(cells[24][45]) ^ int(late)
    current = int(cells[24][27]) ^ int(pin)
    chosen = returned | s | int(pin)
    gap = next((t for t in range(limit) if cells[t][0] == cells[t+1][0] == "0"), None)
    miss = next((t for t in range(1, limit+1, 2) if cells[t][0] == "0"), None)
    # This comparison is after raw sampling. Its result never enters the simulation.
    slots, marked, _ = source(lead(chosen)+suffix)
    commands_after_return = slots[63:]
    writes = 0
    for k, step in enumerate(commands_after_return):
        t = TURN+20*k
        q, incoming = step.phase//2, int(bool(step.incoming))
        if cells[t+4][:3] != f"{incoming}0{q}" or int(cells[t+5][1]) != (q ^ incoming):
            raise AssertionError(("contact", k))
        if step.emitted == "0001":
            if cells[t+20][:4] != "0001":
                raise AssertionError(("write", k))
            writes += 1
        elif step.emitted == "11" and cells[t+20][3:5] != "11":
            raise AssertionError(("issue", k))
    expected = None if marked is None else TURN+20*len(commands_after_return)
    if gap != expected or miss != (None if expected is None else expected+1):
        raise AssertionError(("alarm", gap, expected))
    return Trace(name, result, column, returned, int(cells[24][35]), current,
                 chosen, int(cells[TURN+4][2]), writes, marked, gap, miss)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suffix", nargs="?", default="0000111")
    parser.add_argument("--a", type=int, default=0)
    parser.add_argument("--b", type=int, default=1)
    parser.add_argument("--s", type=int, default=0)
    args = parser.parse_args()
    for changes in ({}, {"early": True}, {"late": True}, {"late": True, "pin": True}):
        print(changes or "ordinary", replay(args.a, args.b, args.s, args.suffix, **changes))


if __name__ == "__main__":
    main()
