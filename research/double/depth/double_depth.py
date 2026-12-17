"""Signed and modular Rule 30 readers from Rule30.DoublePortStation.

Words are finite blank-tail rows in increasing site order, ending at the
rightmost one. Signed decoding accepts extra zeros at the left. All clock
measurements compare the observed row to its own future.
"""
import argparse
from functools import lru_cache
from itertools import islice

from research.double.counter.double_counter import State
from research.double.port.double_port import BASE, sweep
from research.general.rule30.rule30 import Row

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


def _signed_start(stream):
    mask = BASE
    if next(stream):
        mask = 0
        for i in range(16):
            mask |= next(stream) << i
    return State(0, 4*_take_field(stream), _take_field(stream), mask)


def _payload(s):
    table = "0" if s.mask == BASE else "1" + f"{s.mask:016b}"[::-1]
    return table + _field(s.b//4) + _field(s.c)


def install(s, k=None, *, limit=DEFAULT_LIMIT):
    """Signed installation, or modular installation for k+2 low bits.

    The optional limit bounds the size of an individual time column in
    bits. Large programs can require very long columns during preparation.
    Pass limit=None to disable the memory safeguard.
    """
    if k is None:
        _, n = s.coordinates(0)
        start = s.at(-n)
        data = _payload(start)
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


def _age(x, lower, wait, k, budget, *, observed_only=False):
    """Use only the observed bits and their evolution, at doubling delays."""
    # Every truncated right section evolves independently. Enlarge it
    # if the next carry lies outside the section.
    bound = lower if observed_only else budget + (PERIOD << k)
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
            if observed_only:
                return None
            raise ValueError("missing carry within the finite search bound")
        span = min(2*span, bound)


def _observe(window, limit):
    if not window or window[-1] != "1" or set(window) - {"0", "1"}:
        raise ValueError("expected a window ending at the rightmost one")
    if len(window) < HEADER:
        return None
    x, lower = int(window[::-1], 2), len(window)-HEADER
    wait = _wait(x >> lower)
    try:
        start = _signed_start(_fields(sweep(x, wait), lower, limit))
    except StopIteration:
        return None
    return start, x, lower, wait


def probe(window, k, *, limit=DEFAULT_LIMIT):
    """Read k+2 low bits from a signed window. None asks for more cells.

    No assumption about any cell to the left of the observed interval.
    The self-delimiting fields and the necessary carries must all fit.
    """
    if k < 0:
        raise ValueError("expected a nonnegative precision index")
    data = _observe(window, limit)
    if data is None:
        return None
    start, x, lower, wait = data
    n = _age(x, lower, wait, k, 0, observed_only=True)
    return None if n is None else start.at(n).residue(k)


def weigh(window, i=8, j=-15, *, limit=DEFAULT_LIMIT):
    """Read iB+jC exactly when its 32-command drift cancels."""
    if 30*i+16*j != 0:
        raise ValueError("the requested linear form has nonzero drift")
    data = _observe(window, limit)
    if data is None:
        return None
    start, _, _, wait = data
    s = start.at(-wait//64)
    return i*s.b+j*s.c


def _rank(start):
    return (max(0, start.b+1, start.c+1)//32).bit_length()


def snapshot(window, *, limit=DEFAULT_LIMIT):
    """Exact until both registers are below -1. Later aliases are possible.

    Use trial() or sense() to suppress all aliases in zero detection.
    """
    data = _observe(window, limit)
    if data is None:
        return None
    start, x, lower, wait = data
    n = _age(x, lower, wait, _rank(start), 0, observed_only=True)
    return None if n is None else start.at(n)


def trial(window, stopped, *, limit=DEFAULT_LIMIT):
    """Sequential reader. Start with False and keep the returned bit."""
    if stopped:
        return 0, True
    state = snapshot(window, limit=limit)
    if state is None:
        return None
    return state.tag(), state.b < 0 and state.c < 0


def station(s, *, limit=DEFAULT_LIMIT):
    """Alternating left exterior, blank corridor and signed moving patch."""
    _, n = s.coordinates(0)
    start = s.at(-n)
    p = _rank(start)
    gap = (PERIOD << p) - 64*n
    span = 3*(len(_payload(start))+1) + (8192 << p)
    word = install(s, limit=limit)
    return Row(word.rjust(2*gap+span+HEADER, "0"), 1-gap, left="10")


def panel(s, g, p, q, *, limit=DEFAULT_LIMIT):
    """Add an independent controlled OR ten ticks before the first alias."""
    if any(b not in (0, 1) for b in (g, p, q)):
        raise ValueError("expected three bits")
    row = station(s, limit=limit)
    distance = 1-row.start-10
    # Keep the same exterior and extend the stripe to the new control site.
    data = bytearray(row.data, "ascii")
    for i in range(row.start, -distance):
        data[i-row.start] = ord("0") + (i % 2 == 0)
    for i, b in ((-distance, g), (distance+1, p), (distance+2, q)):
        data[i-row.start] = ord("0") + b
    return Row(data.decode("ascii"), row.start, row.left, row.right)


def sense(window, site_zero, *, limit=DEFAULT_LIMIT):
    """Independent observation at any command date on station(s)."""
    if site_zero == 1:
        return 0
    if site_zero != 0:
        raise ValueError("expected the bit at site zero")
    state = snapshot(window, limit=limit)
    return None if state is None else state.tag()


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
        try:
            start = _signed_start(stream)
        except StopIteration as exc:
            raise ValueError("ran out of record cells") from exc
        if next(stream, None) != 1:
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
