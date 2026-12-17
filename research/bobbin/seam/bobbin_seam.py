"""Replay the five-rule binary launches, their parents and their decoded clock ages."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product

from research.bobbin.pops.bobbin_pops import APPEND, Highs, Queue

BANK = "01010"
START = "022042144221111"
END = "142314440142441"
RESULT = "34011002302020"
DECISION = 1913


def literal(a: int, b: int) -> str:
    """One high per digit in a block of five. A dot denotes five zeros."""
    pattern = START + ("0" if a else ".") + ("0" if b else ".") + END
    return "".join(str(int(str(k) == d)) for d in pattern for k in range(5))


def high_state(s: str) -> Highs:
    return Highs(0, tuple(map(int, s)))


def bank(n: int, m: int) -> Highs:
    """Ten complete high sweeps followed by three high pops."""
    s = high_state(BANK * n + START + "0" * m + END)
    for _ in range(10):
        for _ in range(len(s.digits)):
            s = s.pop()
    return s.pop().pop().pop()


def body(bits: str) -> int:
    return sum((int(b) + 1) << i for i, b in enumerate(bits))


def age(i: int, bits: str) -> int:
    return (2 * body(bits) + 5) << i


@dataclass
class Trace:
    """Only the diagnostics record parents. Ordinary steps use the five fixed rules."""

    queue: list[Queue]
    origins: list[tuple[int, int] | None]

    @property
    def empty(self) -> int | None:
        return None if self.queue[-1].bits else len(self.queue) - 1

    def child(self, i: int, k: int) -> int:
        """Index of the k-th emitted bit, including lows."""
        q = self.queue[i]
        if q.bits[0] != "1" or not 0 <= k < len(APPEND[q.phase]):
            raise ValueError("no child at that offset")
        return i + len(q.bits) + k

    def rounds(self, a: int, count: int) -> list[int]:
        """Follow one line of descent through high phases 4, 2 and 0."""
        result = [1914 if a else 1964]
        for _ in range(count):
            i = result[-1]
            for k in (3, 1, 0):
                i = self.child(i, k)
            result.append(i)
        return result

    def branch(self, i: int, t: int) -> int:
        """Locate the first phase-one descendant still pending at launch t."""
        j = self.child(i, 2)
        while j < t:
            j = self.child(j, 2)
        return j


def trace(a: int, b: int, limit: int) -> Trace:
    q = Queue(0, literal(a, b))
    rows = [q]
    origins = [None] * len(q.bits)
    for i in range(limit):
        if not q.bits:
            break
        if q.bits[0] == "1":
            origins.extend((i, k) for k in range(len(APPEND[q.phase])))
        q = q.step()
        rows.append(q)
    return Trace(rows, origins)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=12000)
    args = parser.parse_args()
    if args.limit < 2159:
        parser.error("use a limit of at least 2159")
    print("input   OR      AND     XOR       bank    first empty    highs at last launch")
    for a, b in product((0, 1), repeat=2):
        s = trace(a, b, args.limit)
        print(f"{a}{b}      ", end="")
        for j in (235, 240, DECISION):
            i, k = s.origins[j]
            print(f"{i}.{k:<5}", end="")
        t = 1166 + 80 * (a + b)
        v = s.queue[t].view()
        assert v == high_state(BANK * (a + b) + RESULT)
        print(f" {t}    {str(s.empty or 'unseen'):15}{len(s.queue[-1].view().digits)}")
    print("Each entry i.k identifies the parent command i and emitted bit offset k.")
    print("The stop at the requested limit is a replay cutoff.")


if __name__ == "__main__":
    main()
