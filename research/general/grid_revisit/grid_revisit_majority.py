"""One physical site per input. A fixed pair of observations recognizes threshold."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.general.grid_revisit.grid_revisit_visit_quad_meet_echo import STOCK, TERMINATOR
from research.general.lookup.selector import SLOT, START, _fast, _slow, field
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse


LITERAL = _fast(1)+SLOT[1]*4+_fast(1)+SLOT[1]*56
END = _slow(0)+SLOT[1]*2+field(TERMINATOR)


def pin(n, j):
    if not 0 <= j < n:
        raise IndexError(j)
    return 832+9476*(n-j)


def cutoff(n, k):
    if n < 0 or k < 0:
        raise ValueError("expected a nonnegative length and threshold")
    return 4+1896*(1+9*n+max(n+1-k, 0))


@lru_cache(maxsize=12)
def template(n):
    """Translated Measure.row on an all-zero assignment. No input values are read."""
    raw = START+LITERAL*n+END
    if len(raw) != 1058+9476*n:
        raise RuntimeError("inconsistent source widths")
    v = int((raw+STOCK)[::-1], 2)
    for _ in range(8):
        v ^= (v << 1) | (v << 2)
    data = f"{v:0{len(raw)+len(STOCK)}b}"[::-1]
    result = Row(data[:len(raw)][::-1], 746, data[len(raw):len(raw)+632])
    if any(result[pin(n, j)] for j in range(n)):
        raise RuntimeError("nonzero pin in template")
    return result


@lru_cache(maxsize=8)
def patch(r):
    """Prepare the cutoff independently of all literal values."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin before preparing the cutoff")
    # First four rows of the common prelude, then the repeating Q phase.
    ref = template(0)
    windows = [(t, t-r, 2) for t in range(16)]
    values = sample(ref, windows)[1]
    drive = "".join(str(int(pair[::-1], 2)) for pair in values)
    clock = drive[:4]+(drive[4:]*(r//12+1))[:r-4]
    return _inverse("10", r, clock)


@dataclass(frozen=True)
class Layout:
    n: int
    k: int
    deadline: int
    row: Row

    def load(self, word):
        if len(binary(word)) != self.n:
            raise ValueError("expected a word of the declared length")
        out = bytearray(self.row.data, "ascii")
        for j, bit in enumerate(word.encode()):
            out[pin(self.n, j)-self.row.start] = bit
        return Row(out.decode(), self.row.start, self.row.left, self.row.right)


@lru_cache(maxsize=8)
def layout(n, k=None):
    """k defaults to strict majority. A loaded word is accepted iff it has ≥ k ones."""
    if k is None:
        k = n//2+1
    r = cutoff(n, k)
    ref = template(n)
    data = patch(r)+cone(ref, -r, ref.start+len(ref.data))
    return Layout(n, k, r, Row(data, -4*r-2, "01"))


class Report(NamedTuple):
    engine: str
    through: int
    first: int | None

    @property
    def result(self):
        return self.first is not None


def watch(row, through, *, backend="auto"):
    """Scan without receiving the pins, expected population or result.

    A report at t compares site -12 then and site 0 at t+12.
    """
    if through < 12:
        raise ValueError("expected at least twelve ticks")
    engine, samples = sample(row, ((t, -12, 13) for t in range(through+1)), backend)
    hit = next((t for t in range(through-11)
                if samples[t][0] == "1" and samples[t+12][12] == "0"), None)
    return Report(engine, through, hit)


def replay(word, k=None, *, backend="auto"):
    config = layout(len(binary(word)), k)
    return watch(config.load(word), config.deadline, backend=backend)


def zero(word, *, backend="auto"):
    """All zeroes, using one complemented pin per argument."""
    bits = "".join(str(1-int(c)) for c in binary(word))
    return replay(bits, len(bits), backend=backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--at-least", type=int)
    mode.add_argument("--zero", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    bits = binary(args.word)
    if args.zero:
        bits = "".join(str(1-int(c)) for c in bits)
    plan = layout(len(bits), len(bits) if args.zero else args.at_least)
    report = watch(plan.load(bits), plan.deadline, backend=args.backend)
    print("runner", report.engine)
    print("all zero" if args.zero else f"at least {plan.k}")
    print("literal sites", *(pin(plan.n, j) for j in range(plan.n)))
    print("checked through tick", report.through)
    print("first report", report.first)
    print("accepted", report.result)


if __name__ == "__main__":
    main()
