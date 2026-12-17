"""Replay a Rule 30 write controlled by a gate 1306 ticks earlier."""
import argparse
from dataclasses import dataclass

from research.general.recurrent.recurrent import DOCK, LEFT, _evolve
from research.general.rule30.rule30 import Row


BASE = 0x33da72c8a39e102544bd5b53853a510951756a876879fa3980c33520b0cf17e6


def load(g, h):
    """The gate signal and the stored bit come from two initial sites."""
    if g not in (0, 1) or h not in (0, 1):
        raise ValueError("both inputs must be bits")
    word = BASE | (g << 21) | (h << 24)
    return Row(DOCK + f"{word:0256b}"[::-1], -272, LEFT)


@dataclass(frozen=True)
class Issue:
    k: int
    gate: int
    old: int
    received: int
    retained: int
    complement: int
    output: int


# Each event gives the tick and physical site on issue zero.
# For every later issue add 52 ticks and move 24 sites left.
EVENTS = ((3176, -1392), (3178, -1041), (4469, -1475),
          (4469, -1467), (4480, -1474), (4482, -1473))


def replay(row, issues, edit=None, gate=False, memory=False, output=False):
    """One exact cone for all issues, including the overlapping signals.

    The optional comparison changes selected gate, memory and output
    cells at one issue only. Later rows keep all consequences of these
    edits. No periodic reset is made.
    """
    if issues < 1 or (edit is not None and not 0 <= edit < issues):
        raise ValueError("need a positive count and an edit within the run")
    if edit is None and (gate or memory or output):
        raise ValueError("need an issue index for a diagnostic edit")
    events = sorted((t+52*k, i-24*k, k, j)
                    for k in range(issues) for j, (t, i) in enumerate(EVENTS))
    lo = min(i-t for t, i, _, _ in events)
    hi = max(i+t for t, i, _, _ in events)
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    now = 0
    samples = [[0]*len(EVENTS) for _ in range(issues)]
    for t, i, k, j in events:
        x = _evolve(x, t-now)
        now = t
        offset = i-lo-t
        if k == edit and ((gate and j == 0) or (memory and j == 4) or (output and j == 5)):
            x ^= 1 << offset
        samples[k][j] = (x >> offset) & 1
    return [Issue(k, *bits) for k, bits in enumerate(samples)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="gate and stored bit at sites 21 and 24")
    parser.add_argument("--issues", type=int, default=8)
    parser.add_argument("--edit", type=int, help="diagnostic issue number")
    parser.add_argument("--gate", action="store_true", help="complement the gate output")
    parser.add_argument("--memory", action="store_true", help="complement the memory input")
    parser.add_argument("--output", action="store_true", help="complement the sampled result")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - {"0", "1"}:
        parser.error("expected two binary digits")
    row = load(*map(int, args.bits))
    print(" k   sent  old    received  retained  complement  output    tick   site")
    for z in replay(row, args.issues, args.edit, args.gate, args.memory, args.output):
        print(f"{z.k:2}     {z.gate}    {z.old}           {z.received}         {z.retained}           "
              f"{z.complement}       {z.output}   {4482+52*z.k:5}  {-1473-24*z.k:5}")
