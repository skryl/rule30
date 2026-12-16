"""Validate receiver candidates for the period-101 eastbound delay lane."""

import argparse
from dataclasses import dataclass
from functools import cache
from sys import stdin

STOCK = 863665196630573900275863889223
FREE = (1 << 32) - 1


def stock(j, n):
    return sum(((STOCK >> ((j+k) % 101)) & 1) << k for k in range(n))


def step(z):
    return z ^ ((z >> 1) | (z >> 2))


@cache
def advance(mask, tail):
    """Return known extra cells and the next allowed five-bit suffix mask."""
    outputs = {step(tail | (v << 2)) & 31 for v in range(32) if mask >> v & 1}
    k = 0
    while k < 5 and len({(v >> k) & 1 for v in outputs}) == 1:
        k += 1
    after = {(v >> k) | (high << (5-k)) for v in outputs for high in range(1 << k)}
    return k, sum(1 << v for v in after)


@dataclass(frozen=True)
class Reception:
    clock: int
    widths: tuple[int, ...]
    messages: tuple[int, ...]
    routes: tuple[int, ...]


def check(face, width, tick, delays, *, bits=24, distinct=10):
    """Return a shared-clock reception certificate or None if the checks fail.

    A mask bit says that the corresponding five sites may follow the known
    prefix. Each step emits three bits for k then 32 bits for the new mask.
    This is the same encoding that Nine.Edge.check consumes.
    """
    delays = tuple(delays)
    if len(delays) < 2 or min(delays) < 0 or len(set(delays)) != len(delays):
        raise ValueError("expected at least two different nonnegative delays")
    if width < 2 or not 0 <= face < (1 << width) or not 1 <= distinct <= bits:
        raise ValueError("invalid face width or message bits")
    if face >> (width-2) != stock(91, 2) or tick < 9*max(delays):
        return None
    clock = None
    messages, widths, routes = [], [], []
    for m in delays:
        wait = 9*m
        z = face | (stock(93, 2*wait) << width)
        edge = 0
        for t in range(wait):
            edge |= (z & 3) << (2*t)
            z = step(z)
        cover = stock(93+11*wait, 2*m+2) ^ (1 << (2*m))
        z = (z % (1 << width)) | (cover << width)
        w, suffix, route = width+2*m+2, FREE, 0
        for t in range(wait, tick):
            if w < 2:
                return None
            edge |= (z & 3) << (2*t)
            k, suffix = advance(suffix, (z >> (w-2)) & 3)
            route |= (k | (suffix << 3)) << (35*(t-wait))
            w += k-2
            z = step(z)
        if w < bits or (clock is not None and edge != clock):
            return None
        clock = edge
        messages.append(z % (1 << bits))
        widths.append(w)
        routes.append(route)
    if len({v % (1 << distinct) for v in messages}) != len(delays):
        return None
    return Reception(clock, tuple(widths), tuple(messages), tuple(routes))


def qualify(lines, delays, *, bits=24, distinct=10, slack=16, back=3):
    """For a stream of candidate scores, test nearby common finish times."""
    seen = set()
    for line in lines:
        n, lo, _, limit, _, face = line.split()
        n, lo, limit, face = int(n), int(lo), int(limit), int(face, 16)
        if limit < lo+slack or n < 2 or (n, lo, face) in seen:
            continue
        seen.add((n, lo, face))
        for t in range(lo, lo-back-1, -1):
            candidate = check(face, n, t, delays, bits=bits, distinct=distinct)
            if candidate is not None:
                yield n, t, face, candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delay", nargs="+", type=int)
    parser.add_argument("--bits", type=int, default=24)
    parser.add_argument("--distinct", type=int, default=10)
    parser.add_argument("--slack", type=int, default=16)
    parser.add_argument("--back", type=int, default=3)
    args = parser.parse_args()
    if args.back < 0 or args.slack < 0:
        parser.error("negative filtering bounds")
    try:
        for n, t, face, hit in qualify(stdin, args.delay, bits=args.bits,
                                       distinct=args.distinct, slack=args.slack, back=args.back):
            print(n, t, hex(face), *hit.messages)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
