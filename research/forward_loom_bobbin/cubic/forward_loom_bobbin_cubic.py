"""Delay any Bobbin tape with a cubic bound in the number of sweeps.

Digits are residues of pending ones modulo five. The raw replay independently
executes each binary appendant and checks both the launch and continuation.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.general.rule30.rule30 import binary


PACK = str.maketrans(dict(zip("01234", ("111011", "2", "0", "101111", "110111"))))


def natural(*values):
    if any(not isinstance(x, int) or x < 0 for x in values):
        raise ValueError("expected nonnegative integers")


@cache
def clock(n):
    """Interior of a box with n pairs of sweeps, n positive."""
    natural(n)
    if n == 0:
        raise ValueError("use release(0, i) for immediate delivery")
    if n == 1:
        return "1", "1111"
    a = (n-1)//2
    b = n-1-a
    left, right = clock(b)
    return ((release(a, 1)+left).translate(PACK)+"111",
            "11"+(right+release(a, 4)).translate(PACK))


def release(n, i):
    """Return a word of residue digits producing i threes after 2n sweeps."""
    natural(n, i)
    if n == 0:
        return "3"*i
    left, right = clock(n)
    return "3" + left + "0"*i + right + "3333"


class Strip(NamedTuple):
    front: str
    mark: str
    back: str

    def fill(self, i):
        natural(i)
        return self.front + self.mark*i + self.back


def timer(k):
    natural(k)
    n = k//2
    if k % 2:
        return Strip(release(n, 1), "1", release(n, 4))
    if not k:
        return Strip("", "3", "")
    left, right = clock(n)
    return Strip("3"+left, "0", right+"3333")


def route(k, r):
    natural(k, r)
    if r >= 5:
        raise ValueError("expected a residue modulo five")
    if not k:
        return Strip("", str(r), "")
    if r == 3:
        return timer(k)
    if r == 4:
        side = timer(k-1)
        return Strip(side.fill(2), "1" if k % 2 else "2", side.fill(3))
    return Strip("", "021"[r] if k % 2 else str(r), "")


class Installation(NamedTuple):
    tape: str
    sites: tuple[int, ...]


class Result(NamedTuple):
    size: int
    launch: int
    copy: int
    queue: str
    verified: int


def prepare(bits, n):
    """n+1 sweeps to the target FIFO. A single initial site per input bit."""
    natural(n)
    parts, sites = [], []

    def on(word):
        parts.extend("0"*int(r)+"1"+"0"*(4-int(r)) for r in word)

    for i, b in enumerate(binary(bits)):
        front, mark, back = route(n+1, i % 5)
        on(front)
        sites.append(5*len(parts)+int(mark))
        if b == "1":
            on(mark)
        else:
            parts.append("00000")
        on(back)
    on(timer(n).fill(len(bits) % 5))
    return Installation("".join(parts), tuple(sites))


def step(word, start):
    """One full sweep of the original five binary rules."""
    output = "".join(TABLE[(start+i) % 5] for i, b in enumerate(word) if b == "1")
    if scan(start+len(word), output) != send(*scan(start, word)):
        raise AssertionError("binary sweep and FIFO disagree")
    return output


def replay(bits, n, extra=100):
    """Compare both a sweep boundary and an arbitrary subsequent command trace."""
    natural(extra)
    z, _ = prepare(bits, n)
    tape, t = z, 0
    for _ in range(n+1):
        tape, t = step(tape, t), t+len(tape)
    if scan(t, tape) != scan(0, bits):
        raise AssertionError(("target FIFO", t))
    first = t
    tape, t = step(tape, t), t+len(tape)
    want, m = step(bits, 0), len(bits)
    if t % 5 != m % 5 or tape != want:
        raise AssertionError(("post-launch mismatch", tape, want, t))
    queue = tape
    for i in range(extra):
        a, b = TABLE[(t+i) % 5], TABLE[(m+i) % 5]
        tape = tape[1:] + (a if tape[:1] == "1" else "")
        want = want[1:] + (b if want[:1] == "1" else "")
        if a != b or tape != want:
            raise AssertionError(("continuation", i, a, b, tape, want))
    return Result(len(z), first, t, queue, extra)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits", nargs="?", default="010100001")
    ap.add_argument("--pairs", type=int, default=10, help="pairs of sweeps in the pulse comparison")
    ap.add_argument("--delay", type=int, default=8, help="extra sweeps before the FIFO launch")
    ap.add_argument("--extra", type=int, default=100, help="further queue commands to check")
    args = ap.parse_args()
    try:
        n = args.pairs
        actual = len(release(n, 1))
        z = replay(args.bits, args.delay, args.extra)
    except ValueError as exc:
        ap.error(str(exc))
    print(f"One pulse at sweep {2*n} uses {actual} records, bound {35*n**3+1}")
    print(f"The repeated one-sweep substitution would use {(5**(2*n+1)-1)//4} records")
    print(f"Original {args.bits!r}, installation {z.size} bits")
    print(f"At command {z.launch} the FIFO and write position agree")
    print(f"At command {z.copy} the full queue {z.queue!r} agrees at phase {z.copy % 5}")
    print(f"Verified {z.verified} additional binary commands")


if __name__ == "__main__":
    main()
