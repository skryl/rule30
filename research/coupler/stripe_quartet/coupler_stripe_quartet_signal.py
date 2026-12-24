"""Recover loaded bits and a downstream address from one target period."""

from argparse import ArgumentParser
from itertools import product

from research.bobbin.logic_return import (
    bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay as relay,
)
from research.coupler.stripe_quartet.coupler_stripe_quartet_carry import (
    bank, signature, split, watch,
)
from research.coupler.stripe_quartet.coupler_stripe_quartet_signal_table import certificate


def invert(raw):
    """Try all possible first states. Keep paths consistent with the observed halves."""
    p = len(raw)//2
    if len(raw) != 2*p or p < 2 or p % 2 or set(raw)-{"0", "1"}:
        raise ValueError("expected a binary trace of length divisible by four")
    _, edges, _ = certificate()
    bits = tuple(map(int, raw))

    def seen(i):
        a, b = bits[i], bits[(i+p) % (2*p)]
        return a+2*b if i % 2 else 2*a+b

    paths = {(i, i): 0 for i, edge in enumerate(edges) if edge[3] == seen(0)}
    for t in range(p):
        following = {}
        for (start, i), word in paths.items():
            for bit in (0, 1):
                j = edges[i][bit]
                if edges[j][3] == seen(t+1):
                    following[start, j] = word | ((bit ^ (t & 1)) << t)
        paths = following
    for (start, end), word in paths.items():
        if end == edges[start][2]:
            yield word


def integrate(changes, initial):
    bits = [initial]
    for c in changes:
        bits.append(bits[-1] ^ int(c))
    if bits[-1] != initial:
        raise ValueError("changes are inconsistent with a period")
    return "".join(map(str, bits[:-1]))


def pulse(data, changes=False):
    """Return the tap at the dates of the observed target, earliest bit first."""
    if set(data)-{"0", "1"}:
        raise ValueError("expected binary data")
    candidates = [integrate(data, b) for b in (0, 1)] if changes else [data]
    words = {v for raw in candidates for v in invert(raw)}
    if len(words) != 1:
        raise ValueError("missing or ambiguous drive")
    half = words.pop()
    p = len(data)//2
    full = half | ((((1 << p)-1) ^ half) << p)
    # The transition from a snapshot uses the input one tick earlier.
    return (full >> 1) | ((full & 1) << (2*p-1))


def recover(data, n, elapsed, changes=False, width=128):
    """Use the period break to locate the original load and read its lower prefix."""
    size = len(data)
    gap = 4 << n
    if size < 2*gap or size & (size-1):
        raise ValueError("the target period must come from at least the loaded rank")
    east, west = pulse(data, changes), 0
    mask = (1 << size)-1

    def rotate(seq, count):
        return ((seq >> count) | (seq << (size-count))) & mask

    def both_repeat(x, y):
        return x == rotate(x, gap) and y == rotate(y, gap)

    # Invert the literal moving Rule 30 equation on adjacent time histories.
    # A reverse step costs two input columns of storage plus the current count.
    def earlier(x, y):
        return y, rotate(x, 1) ^ (y | x)

    distance = 0
    checkpoint = (east, west)
    limit = 1
    while not both_repeat(east, west):
        last = east
        east, west = earlier(east, west)
        distance += 1
        if (east, west) == checkpoint:
            raise ValueError("no loaded period break")
        if distance == limit:
            checkpoint = east, west
            limit *= 2
    if distance == 0 or rotate(last, gap) != mask ^ last:
        raise ValueError("missing alternating input")
    k = bank.locate(n, width)
    address = k+distance-1
    index = (-elapsed) % size
    answer = [last >> index & 1]
    for rank in reversed(range(n)):
        below = bank.locate(rank, width)
        for _ in range(k-1-below):
            east, west = earlier(east, west)
        answer.append(east >> index & 1)
        east, west = earlier(east, west)
        k = below
    return address, tuple(reversed(answer))


def trials(rank=1, *, comparison=False, backend="auto"):
    """Verify all incoming words at one common downstream address."""
    if rank not in (1, 2):
        raise ValueError("replay supports upper rank 1 or 2")
    n = rank-1
    p = 4 << rank
    if rank == 1:
        tap, elapsed = 118, 1929
    else:
        tap, _, safe = relay.find_gate()
        elapsed = safe+448
    reports, traces = [], []
    for word in product((0, 1), repeat=n+1):
        q = word[-1]
        if comparison:
            case = bank.comparison(2-q, 1+q, word[:-1], backend=backend)
        else:
            case = bank.direct(q, word[:-1])
        row, s = case[:2]
        name, trace = watch(row, s+elapsed, tap, 4*p, backend)
        target, delta = signature(trace, 2*p)
        for data, changes in ((target, False), (delta, True)):
            result = recover(data, n, elapsed, changes)
            if result != (tap, word):
                raise AssertionError(("decoder", result, tap, word))
        for previous in traces:
            split(previous, trace, 2*p)
        traces.append(trace)
        reports.append((name, word, tap+8, s+elapsed, target, delta))
    return reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, choices=(1, 2), default=1)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for name, bits, site, date, target, _ in trials(
            args.rank, comparison=args.compare, backend=args.backend):
        print(f"{name}  tick {date}  {target}  decoded target {site}  bits "
              f"{''.join(map(str, bits))}", flush=True)


if __name__ == "__main__":
    main()
