"""Read one-tick controls on a single growing five-rule orbit."""

from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.contact.bobbin_contact import HALF, READ, WRITE, initial
from research.bobbin.pin.bobbin_pin import step

P = 256
K = 15
SIZE = 1 << K
SIGNATURE = 0xF5D6A072BA6AEEE7CCF4E7FAA667615F15C830B41C2BFAA79F6C77F4DFEAA3FD


@dataclass(frozen=True)
class Visit:
    tick: int
    label: int
    old: int
    inputs: int

    @property
    def toggle(self) -> int:
        return int(bool(self.inputs))

    @property
    def new(self) -> int:
        return self.old ^ self.toggle


@dataclass(frozen=True)
class Orbit:
    taps: tuple[int, ...]
    counts: tuple[int, ...]
    visits: tuple[Visit, ...]

    @property
    def signature(self) -> int:
        return sum((count & 1) << i for i, count in enumerate(self.counts))

    def witness(self, mask: int, old: int | None = None) -> tuple[Visit, Visit]:
        if not 0 < mask < SIZE or old not in (0, 1, None):
            raise ValueError("use a nonempty 15-bit mask and an optional binary target")
        for x in self.visits:
            y = self.visits[x.label ^ mask]
            if x.toggle == 0 and y.toggle == 1:
                def match(v: Visit) -> Visit:
                    if old is None or old == v.old:
                        return v
                    return Visit(v.tick + HALF, v.label, 1 - v.old, v.inputs)

                return match(x), match(y)
        raise AssertionError("a nonzero mask preserved an odd-weight table")


@cache
def record() -> Orbit:
    """Read the complete 59-cell half-cycle once, including all 256 phases."""
    x = y = initial(1, 1)
    taps: list[int] = []
    samples = []
    counts = [0] * P
    check = P
    for t in range(HALF):
        if not t % P:
            samples.append(y)
        counts[t % P] += bool(y & 6)
        y = step(y)
        if t + 1 == check:
            taps.append((x ^ y).bit_length() - 1)
            check *= 2
    if y != x ^ 1 or taps[-1] != 0 or len(set(taps)) != K + 1:
        raise AssertionError("failed physical tap alignment")

    by_label = {}
    for i in range(SIZE):
        m = WRITE // P + i
        y = samples[m % SIZE] ^ (m // SIZE & 1)
        label = sum(((y >> j) & 1) << k for k, j in enumerate(taps[:-1]))
        if label in by_label:
            raise AssertionError("tap vector repeated")
        by_label[label] = Visit(WRITE + P * i, label, y & 1, (y >> 1) & 3)
    return Orbit(tuple(taps), tuple(counts), tuple(by_label[i] for i in range(SIZE)))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mask", type=lambda s: int(s, 0), default=1)
    parser.add_argument("--target", type=int, choices=(0, 1))
    args = parser.parse_args()
    r = record()
    print("Taps relative to the high", *r.taps)
    print("Number of full-degree phases", r.signature.bit_count())
    print("Toggles in phase zero", r.counts[0], "of", SIZE)
    x, y = r.witness(args.mask, args.target)
    print("tick          label   east pair   old   new")
    for v in (x, y):
        inputs = f"{v.inputs:02b}"[::-1]
        print(f"{v.tick:9}     {v.label:#06x}     {inputs}       {v.old}     {v.new}")
    if max(x.tick, y.tick) >= READ:
        print("Matching the old target used a visit after the head read.")


if __name__ == "__main__":
    main()
