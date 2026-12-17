"""Compare exact binary queue orbits with the finite high-command test."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

APPEND = ("10000", "00100", "01000", "0", "00110")
OFFSETS = ((0,), (2,), (1,), (), (2, 3))
GROWING = "00000010010000"
TRANSIENT = "001011100000"
DIGITS = tuple[int, ...]


@dataclass(frozen=True)
class Queue:
    phase: int
    bits: str

    def step(self) -> Queue:
        if not self.bits:
            return self
        suffix = APPEND[self.phase] if self.bits[0] == "1" else ""
        return Queue((self.phase + 1) % 5, self.bits[1:] + suffix)

    def after(self, duration: int) -> Queue:
        s = self
        for _ in range(duration):
            s = s.step()
        return s

    def view(self) -> Highs:
        digits = tuple((self.phase + i) % 5 for i, b in enumerate(self.bits) if b == "1")
        return Highs((self.phase + len(self.bits)) % 5, digits)


@dataclass(frozen=True)
class Highs:
    write: int
    digits: DIGITS

    def pop(self) -> Highs:
        if not self.digits:
            return self
        r = self.digits[0]
        children = tuple((self.write + i) % 5 for i in OFFSETS[r])
        return Highs((self.write + (r == 3)) % 5, self.digits[1:] + children)

    def history(self, size: int) -> DIGITS:
        s = self
        result = []
        for _ in range(size):
            if not s.digits:
                break
            result.append(s.digits[0])
            s = s.pop()
        return tuple(result)


def cycle(s: Highs, n: int) -> int | None:
    """Return the certified binary period after the current queue drains."""
    if n < 1:
        raise ValueError("the proposed period must be positive")
    h = len(s.digits) + 3 * n
    seen = s.history(h)
    if len(seen) < h or seen[n:] != seen[:-n]:
        return None
    return sum(len(APPEND[r]) for r in seen[:n])


def states(seen: DIGITS) -> int:
    """Least states of an autonomous generator matching this prefix, one high per step."""
    size = len(seen)
    best = size
    shared = [0] * size
    for j in reversed(range(1, size)):
        for i in range(j):
            shared[i] = 1 + shared[i + 1] if seen[i] == seen[j] else 0
            if shared[i] == size - j:
                best = j
    return best


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default=GROWING)
    parser.add_argument("--cut", type=int, default=0)
    parser.add_argument("--period", type=int, default=3)
    parser.add_argument("--highs", type=int, default=60)
    args = parser.parse_args()
    if set(args.bits) - {"0", "1"}:
        parser.error("use a binary input")
    if min(args.cut, args.highs) < 0 or args.period <= 0:
        parser.error("use a nonnegative cut and count, with a positive period")
    q = Queue(0, args.bits).after(args.cut)
    s = q.view()
    seen = s.history(args.highs)
    n = args.period
    print("binary phase", q.phase, "bits", q.bits or "empty")
    print("write phase", s.write, "pending highs", len(s.digits))
    print("popped commands", "".join(map(str, seen)) or "empty")
    print("minimum states for this prefix at one high per step", states(seen))
    print("test length", len(s.digits) + 3 * n)
    d = cycle(s, n)
    if d is None:
        print("no live return after", n, "highs")
        return
    old = q.after(len(q.bits))
    print("binary return after", d, "commands from cut", args.cut + len(q.bits))
    print("verified by direct binary replay", old.after(d) == old)


if __name__ == "__main__":
    main()
