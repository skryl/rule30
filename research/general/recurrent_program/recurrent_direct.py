"""A second receiver on the same two-input recurrent circuit."""
import argparse
from dataclasses import dataclass

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent.recurrent_flow import load


@dataclass(frozen=True)
class Reading:
    k: int
    sent: int
    stored: int
    command: int
    center: int
    right: int
    output: int

    @property
    def memory(self):
        return self.center | self.right


EVENTS = ((6920, -3120), (6922, -2769), (8640, -2596),
          (8640, -2595), (8640, -2594), (8641, -2595))


def replay(row, count, edit=None, sender=False, receiver=False):
    """One cone for every sample. Either edit changes a single cell."""
    if count < 1 or (edit is not None and not 0 <= edit < count):
        raise ValueError("need a positive count and an edit within the run")
    if edit is None and (sender or receiver):
        raise ValueError("need an issue index for an edit")
    events = sorted((t+52*k, i-24*k, k, j)
                    for k in range(count) for j, (t, i) in enumerate(EVENTS))
    lo = min(i-t for t, i, _, _ in events)
    hi = max(i+t for t, i, _, _ in events)
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    samples = [[0]*len(EVENTS) for _ in range(count)]
    now = 0
    for t, i, k, j in events:
        x = _evolve(x, t-now)
        now = t
        offset = i-lo-t
        if k == edit and ((sender and j == 0) or (receiver and j == 5)):
            x ^= 1 << offset
        samples[k][j] = (x >> offset) & 1
    return [Reading(k, *bits) for k, bits in enumerate(samples)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="two input bits")
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--edit", type=int, help="comparison issue number")
    parser.add_argument("--sender", action="store_true", help="flip the sending gate output")
    parser.add_argument("--receiver", action="store_true", help="flip the receiving gate output")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - {"0", "1"}:
        parser.error("expected two binary digits")
    row = load(*map(int, args.bits))
    print(" k   sent  stored    receiving triple   memory   result")
    for v in replay(row, args.count, args.edit, args.sender, args.receiver):
        print(f"{v.k:2}      {v.sent}       {v.stored}                 "
              f"{v.command}{v.center}{v.right}        {v.memory}        {v.output}")
