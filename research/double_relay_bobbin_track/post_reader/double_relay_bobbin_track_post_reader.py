"""Dovetail job codes and time disclosure, mirroring Post.Reader in Lean.

The queue decoder uses only a receipt date and its power-of-two exponent.
The example computes moving contacts on a small source, then uses the
courier travel formula. It does not simulate those multi-billion-tick trips.
"""

from typing import NamedTuple


class Job(NamedTuple):
    """Opcodes 0,1 are incX,incY. Values 2j+2,2j+3 are decX j,decY j."""

    table: tuple[int, ...]
    pc: int
    x: int
    y: int


def key(x, y):
    if x < 0 or y < 0:
        raise ValueError("expected two natural numbers")
    return (2*y+1) << x


def split(n):
    if n < 0:
        raise ValueError("negative code")
    if not n:
        return 0, 0
    zeros = (n & -n).bit_length()-1
    return zeros, n >> (zeros+1)


def pack(job):
    code = 0
    for op in reversed(job.table):
        code = key(op, code)
    return key(job.pc, key(job.x, key(job.y, code)))


def trial(job, k):
    return key(k, pack(job))


def visit(stage):
    _, code = split(stage)
    pc, code = split(code)
    x, code = split(code)
    y, code = split(code)
    ops = []
    while code:
        op, code = split(code)
        ops.append(op)
    return Job(tuple(ops), pc, x, y)


def parse(value):
    """Invert body(queue)/2 + 2 + count on nonempty queues."""
    if value % 8 not in (2, 3, 5, 6):
        raise ValueError("invalid live head")
    count = 70 if value % 8 < 4 else 105
    code = 2*(value-2-count)
    if code <= 0:
        raise ValueError("missing queue")
    letters = []
    while code:
        code, digit = divmod(code, 8)
        if digit not in (4, 6):
            raise ValueError("invalid queue digit")
        letters.append("1" if digit == 6 else "0")
    return "".join(letters)


class Contact(NamedTuple):
    tick: int
    site: int
    queue: str


def recover(exponent, receipt):
    """Decode one order on the power-of-two Dovetail schedule."""
    if exponent < 1 or receipt <= 0 or exponent >= receipt.bit_length():
        raise ValueError("invalid scale or receipt")
    quantum = 1 << exponent
    coarse = receipt // (64361*quantum)
    turns = coarse + (receipt*pow(3, exponent, 5)-coarse) % 5
    tick = quantum*turns
    hops, residue = divmod(receipt-tick, 64360)
    gap = tick-hops
    if residue or hops <= 0 or not 126 <= gap <= 4*quantum:
        raise ValueError("inconsistent flight")
    return Contact(tick, 164+hops, parse(turns-70*(gap-126)))


if __name__ == "__main__":
    from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import miniature

    for x in range(2):
        job = Job((10, 0, 2), 0, x, 0)
        print(job, [trial(job, k) for k in range(3)])
    for word in ("01", "11"):
        for contact in miniature(word)[1:]:
            arrival = contact.tick+64360*(contact.site-164)
            print(word, contact.rank, arrival, recover(3+3*contact.rank, arrival))
