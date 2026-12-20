"""Replay a renewable positive-time register on the raw Rule 30 orbit.

The compiler packs common stock once. Every observation, including
the trials with one modified contact, uses the ordinary forward runner.
"""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_fifteen import iterate, masks
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, SECOND, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ADAPTERS = {"K": 0x6DEDE, "F": 0x6DEE0, "0": 0x6DEE8, "1": 0x6DEDF}


def span(k: int) -> int:
    return 19 + 3493*k


def ticks(k: int) -> int:
    return 4 + 2385*k


def _check(p: int, q: int, k: int):
    if p not in (0, 1) or q not in (0, 1) or k < 1:
        raise ValueError("expected two bits and a positive scale")


def _pack(word: int, length: int, k: int) -> int:
    """Simultaneous inverse columns for the program-only preload."""
    if length == 0:
        return 0
    cycles = PULSE * (159*k)
    depth = len(cycles)
    output = 0
    for i, (_, hot) in enumerate(iterate(masks(cycles), word, length, depth)):
        output |= (hot >> (depth-1)) << i
    return output


@lru_cache(maxsize=64)
def stock(program: str, k: int = 1) -> int:
    """Generate the exact prefix used by all inputs to the program."""
    if k < 1 or any(o not in ADAPTERS for o in program):
        raise ValueError("expected scale >= 1 and commands in KF01")
    if not program:
        return 0
    suffix = stock(program[1:], k)
    width = span(k)*(len(program)-1)
    records = sum(SECOND << (3493*i) for i in range(k))
    raw = records | (_pack(suffix, width, k) << (3493*k))
    return ADAPTERS[program[0]] | (_prepare(PULSE[:4], raw, width+3493*k) << 19)


def initial(p: int, q: int, program: str, k: int = 1) -> Row:
    """Truncate the common program just after the final observed ray."""
    _check(p, q, k)
    n = span(k)*len(program)
    prefix = 4 | (1-p) | ((1-q) << 1)
    word = prefix | (_prepare("2", stock(program, k), n) << 3)
    return Row(f"{word:0{n+3}b}", -2-n)


def contact(k: int, j: int) -> tuple[int, int]:
    t = 1 + ticks(k)*j
    return t, t-(2+span(k)*j)


def observe(row: Row, length: int, k: int = 1, *, flip=None, backend="auto"):
    """Read one physical cell per round, including the initial AND.

    The optional diagnostic toggles one contact after reading it.
    """
    if k < 1 or length < 0 or (flip is not None and not 0 <= flip < length):
        raise ValueError("invalid scale, length or diagnostic index")
    requests = [(*contact(k, i), 1) for i in range(length+1)]
    engine, data = sample(row, requests, backend,
                          flip=contact(k, flip) if flip is not None else None)
    return engine, "".join(data)


def raw_gate(p: int, q: int, k: int = 1, east: int = 0, backend="auto"):
    """Place two arbitrary neighboring bits for OR and its following flip."""
    _check(p, q, k)
    if east < 0:
        raise ValueError("expected a nonnegative eastern mask")
    n = max(2, east.bit_length())
    body = stock("KF", k) | q
    bits = east | (p << n) | (body << (n+1))
    width = n+1+2*span(k)
    row = Row(f"{bits:0{width}b}", 1-width)
    windows = [(ticks(k)*i, ticks(k)*i-(n+span(k)*i), 1) for i in (1, 2)]
    engine, (either, nor) = sample(row, windows, backend)
    return engine, int(either), int(nor)


def wave(p: int, q: int, rounds: int, *, flip=False, backend="auto"):
    """Repeated front-speed read on a literal period-3493 west side."""
    _check(p, q, 1)
    if rounds < 1:
        raise ValueError("expected at least one round")
    head = 0x11914C | (1-p) | ((1-q) << 1)
    period = _prepare(PULSE[:5], SECOND, 3493)
    row = Row(f"{head:022b}", -21, f"{period:03493b}"[::-1])
    windows = [(1, -1, 1)] + [
        (5+2385*i, -16-1108*i, 1) for i in range(1, rounds+1)
    ]
    engine, data = sample(row, windows, backend, flip=(1, -1) if flip else None)
    return engine, "".join(data)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="KFF01K", help="K keep, F flip, 0 clear, 1 set")
    parser.add_argument("-k", type=int, default=1, help="positive record count")
    args = parser.parse_args()
    print("p q  instructions  contacts  runner")
    for p, q in product((0, 1), repeat=2):
        row = initial(p, q, args.program, args.k)
        engine, bits = observe(row, len(args.program), args.k)
        print(f"{p} {q}  {args.program:12}  {bits:8}  {engine}")


if __name__ == "__main__":
    main()
