"""Moving signed and modular Rule 30 readers from Rule30.DoublePortLive.

Words are finite blank-tail rows in increasing site order, ending at the
rightmost one. Signed decoding accepts extra zeros at the left. All clock
measurements compare the observed row to its own future.
"""
import argparse
from functools import lru_cache
from itertools import islice

from double_counter import State
from double_port import BASE, sweep

PERIOD = 4096
HEADER = 30
DEFAULT_LIMIT = 1 << 27


def evolve(word, ticks=64):
    """Evolve the full blank-tail patch, including both expanding fronts."""
    if ticks < 0:
        raise ValueError("expected a nonnegative duration")
    x = int(word[::-1], 2)
    for _ in range(ticks):
        x = (x << 2) ^ ((x << 1) | x)
    return f"{x:b}"[::-1]


@lru_cache(maxsize=16)
def _columns(x):
    """Little-endian time columns on the two lowest controller rays."""
    a = b = 0
    seed = x
    for t in range(PERIOD):
        a |= (x & 1) << t
        b |= ((x >> 1) & 1) << t
        x = sweep(x, 1)
    if x != seed:
        raise ValueError("expected a returning controller")
    return a, b, PERIOD


def _extend(a, b, period, initial, limit):
    """Integrate the XOR recurrence for one more ray, at all times."""
    toggle = a | b
    if toggle.bit_count() & 1:
        if limit is not None and 2*period > limit:
            raise OverflowError(f"next temporal column requires {2*period} bits")
        toggle |= toggle << period
        a |= a << period
        period *= 2
    mask = (1 << period) - 1
    lower = (toggle << 1) & mask
    step = 1
    while step < period:
        lower ^= (lower << step) & mask
        step *= 2
    if initial:
        lower ^= mask
    return lower, a, period


def _record(head, data, limit):
    if limit is not None and limit < PERIOD:
        raise OverflowError(f"initial temporal column requires {PERIOD} bits")
    a, b, p = _columns(head)
    x = head
    for i, bit in enumerate(data + "1"):
        while (a | b).bit_count() & 1:
            # A growing ray supplies a clock bit. Its initial value is zero.
            x <<= 1
            a, b, p = _extend(a, b, p, 0, limit)
        x = 2*x + int(bit)
        if i != len(data):
            a, b, p = _extend(a, b, p, int(bit), limit)
    return f"{x:b}"[::-1]


def _fields(x, lower, limit):
    """Read permanent bits, following the doubling rays encountered."""
    if limit is not None and limit < PERIOD:
        raise OverflowError(f"initial temporal column requires {PERIOD} bits")
    a, b, p = _columns(x >> lower)
    lag = 0
    for i in reversed(range(lower)):
        initial = (x >> i) & 1
        grows = (a | b).bit_count() & 1
        previous = p
        a, b, p = _extend(a, b, p, initial, limit)
        bit = (a >> lag) & 1
        if grows:
            lag += previous*bit
        else:
            yield bit
    raise ValueError("ran out of record cells")


def _field(z):
    if z == 0:
        return "0"
    bits = str(int(z < 0)) + f"{abs(z):b}"[::-1]
    return "".join("1"+b for b in bits) + "0"


def _take_field(stream):
    raw = []
    while next(stream):
        raw.append(next(stream))
    value = sum(bit << i for i, bit in enumerate(raw[1:]))
    return -value if raw and raw[0] else value


def install(s, k=None, *, limit=DEFAULT_LIMIT):
    """Signed installation, or modular installation for k+2 low bits.

    The optional limit bounds the size of an individual time column in
    bits. Large programs can require very long columns during preparation.
    Pass limit=None to disable the memory safeguard.
    """
    if k is None:
        _, n = s.coordinates(0)
        start = s.at(-n)
        table = "0" if s.mask == BASE else "1" + f"{s.mask:016b}"[::-1]
        data = table + _field(start.b//4) + _field(start.c)
    else:
        c, n = s.coordinates(k)
        start = State(0, 0, c, s.mask)
        data = f"{s.mask:016b}"[::-1] + f"{c:b}"[::-1]
    return evolve(_record(start.port(wide=True), data, limit), 64*n)


def _wait(head):
    for i in range(64):
        # The four phase taps and both B taps. See Depth.checkpoint.
        if (not (head & ((1 << 12) | (1 << 9) | 8)) and
                not sweep(head, 10) & 16 and not sweep(head, 14) & 2 and
                not sweep(head, 19) & 64):
            return 64*i
        head = sweep(head, 64)
    raise ValueError("no clock checkpoint")


def _slice(x, old, new):
    """Keep the header and new lower rays. Pad the blank side if needed."""
    return x >> (old-new) if old >= new else x << (new-old)


def _age(x, lower, wait, k, budget):
    """Use only the observed bits and their evolution, at doubling delays."""
    # Every truncated right section evolves independently. Enlarge it
    # if the next carry lies outside the section.
    bound = budget + (PERIOD << k)
    span = min(64, bound)
    while True:
        y = sweep(_slice(x, lower, span), wait)
        lag = wait
        for i in range(k):
            p = PERIOD << i
            z = sweep(y, p)
            carry = (z ^ y).bit_length() - 1
            if carry < 0:
                break
            if (y >> carry) & 1:
                y = z
                lag += p
        else:
            return (-lag//64) % (64 << k)
        if span == bound:
            raise ValueError("missing carry within the finite search bound")
        span = min(2*span, bound)


def decode(word, k=None, *, limit=DEFAULT_LIMIT):
    """Recover a signed state from one whole word, or residues for a modular one."""
    if len(word) < HEADER or word[-1] != "1" or set(word) - {"0", "1"}:
        raise ValueError("expected a finite word ending at the rightmost one")
    if k is not None and k < 0:
        raise ValueError("expected a nonnegative precision index")
    x, lower = int(word[::-1], 2), len(word)-HEADER
    wait = _wait(x >> lower)
    if k is None:
        # Signed fields terminate themselves, so stop as soon as both
        # fields and the final sentinel have been read.
        stream = _fields(sweep(x, wait), lower, limit)
        mask = sum(next(stream) << i for i in range(16)) if next(stream) else BASE
        start = State(0, 4*_take_field(stream), _take_field(stream), mask)
        if next(stream) != 1:
            raise ValueError("missing sentinel")
        precision = max(1, (lower//8192).bit_length())
        return start.at(_age(x, lower, wait, precision, 3*(lower+1)))
    span = 3*(19+k)
    stream = _fields(sweep(_slice(x, lower, span), wait), span, limit)
    mask = sum(next(stream) << i for i in range(16))
    body = sum(bit << i for i, bit in enumerate(islice(stream, k+3)))
    if not body:
        raise ValueError("missing sentinel")
    start = State(0, 0, body ^ (1 << (body.bit_length()-1)), mask)
    return start.at(_age(x, lower, wait, k, span)).residue(k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("c", type=int)
    parser.add_argument("--mask", type=lambda v: int(v, 0), default=BASE)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--precision", type=int, metavar="K")
    parser.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help="maximum column bits")
    args = parser.parse_args()
    s = State(args.a, args.b, args.c, args.mask)
    k = args.precision
    current = evolve(install(s, k, limit=args.limit), 64*args.rounds)
    result = decode(current, k, limit=args.limit)
    print(f"{len(current)} cells gave {result}, flags {result.tag()}")
    expected = s.at(args.rounds)
    if result != (expected if k is None else expected.residue(k)):
        raise AssertionError("counter discrepancy")


if __name__ == "__main__":
    main()
