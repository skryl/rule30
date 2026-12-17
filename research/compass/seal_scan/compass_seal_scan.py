"""Verify Sentinel rows by forward positions on binary edge measurements.

For a fixed table, the verifier has finite control on these binary inputs.
The conversion of a physical row to the two measurements remains external.
"""

from argparse import ArgumentParser
from itertools import chain, zip_longest

from research.compass_bell.overview import compass_bell as bell
from research.compass.sentinel import compass_sentinel as sentinel
from research.compass.seal.compass_seal import replay
from research.general.rule30.rule30 import Program


class Invalid(ValueError):
    """A candidate violates the Bell digit grammar."""


def total(n):
    """One forward pass over the six-bit groups."""
    if n < 0:
        raise Invalid("negative index")
    r, sign = 0, 1
    while n:
        r = (r+sign*(n & 63)) % 13
        n >>= 6
        sign = -sign
    return r


def label(active, bit):
    if bit is None:
        return 0
    return ((10, 1), (4, 3))[active][int(bit)]


def bit(r):
    return None if not r else "1" if r in (1, 3) else "0"


def charge(odd, active, b):
    d = ((3, 25), (9, 23))[active][int(b)]
    return 26-d if odd else d


def tape(p, n):
    """Stream the tape and return the unread terminal suffix as a cursor."""
    r = total(n)
    phase, odd = 0, False
    while n and not n & 63:
        n >>= 6
        phase, odd = (phase+1) % p.size, not odd
    if not n & 1:
        raise Invalid("bad alignment")
    n -= 1
    while r:
        if not n:
            raise Invalid("missing digit")
        b = bit(r)
        if r != label(phase == p.mark, b):
            raise Invalid("bad label")
        d = n & 63
        s = (r + (-1 if odd else 1)*(63-d)) % 13
        fee = charge(odd, phase == p.mark, b)
        phase, odd = (phase+1) % p.size, not odd
        if s:
            fee += 13 + charge(odd, phase == p.mark, bit(s))
        if d != 63-fee:
            raise Invalid("bad digit")
        yield b
        r, n = s, n >> 6
    return n


def history(p, e):
    """One forward head finds the terminal. Another supplies a unary mask."""
    it = tape(p, e)
    while True:
        try:
            next(it)
        except StopIteration as stop:
            x = stop.value
            break
    carry = 0
    while not e & 1:
        if not e or e & 63 or (x ^ carry) & 1:
            raise Invalid("bad history bit")
        b = x % 4 == carry % 4
        yield str(int(b))
        carry = (carry+(40 if b else 14))//2
        x >>= 1
        e >>= 6
    if x != 12+26*bell.encode_program(p)+carry:
        raise Invalid("terminal mismatch")


def original(p, s):
    if not s & 1:
        raise Invalid("initial history")
    x = yield from tape(p, s)
    if x != 12+26*bell.encode_program(p):
        raise Invalid("wrong table")


def emissions(p, e):
    phase = 0
    for b in history(p, e):
        if b == "1":
            yield from p.program.rules[phase]
        phase = (phase+1) % p.size


def check(p, s, e):
    """Compare two streams, with independent copies of the forward heads."""
    try:
        data = chain(history(p, e), tape(p, e))
        requested = chain(original(p, s), emissions(p, e))
        return all(a == b for a, b in zip_longest(data, requested))
    except Invalid:
        return False


def accept(p, row):
    width = row.right-row.left-8
    s = (4-row.left-row.right)//64
    return width % 64 == 2 and check(p, s, width//64)


def alarm(p, row):
    return row.bit and accept(p, row)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("ticks", nargs="*", type=int, default=[0, 1, 2, 97])
    args = parser.parse_args()
    p = bell.Target(Program(tuple(args.rules.split(","))), args.mark)
    q = sentinel.target(p)
    mode, rows = replay(q, sentinel.load(p, args.word), args.ticks, backend=args.backend)
    print(mode, "period and edge laws")
    for t, row in zip(args.ticks, rows, strict=True):
        print(t, "raw", row.bit, "accepted", accept(q, row), "alarm", alarm(q, row))
