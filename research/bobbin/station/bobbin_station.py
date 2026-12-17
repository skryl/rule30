"""A single prepared Rule 30 row emits eight selected five-rule events.

The ordinary replay only updates a packed row. The five-rule source provides
a separate cross-check. Diagnostic copies never feed the ordinary replay.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.quad.command.quad_command import (
    BODY, COMMANDS, PERIOD, RECOVER, RESPONSE, SENSOR, STATE_ONE,
    block, evolve, signature,
)
from research.quad.command_pair.quad_command_pair import BASE
from research.quad.command_relay.quad_command_relay import LINKS, SCRIPT

PREFIX = SCRIPT[:288]
GATES = ((0, 1), (2, 0), (3, 0), (4, 1), (5, 1), (6, 6))
WATCH = signature("erase", 0)
ANSWERS = (8, 552, 5992, 20136, 37816, 57400, 78072)


def inverse(y: int, width: int, center: int, right: int) -> int:
    """Recover a whole predecessor word from east to west in parallel.

    State d counts consecutive zeros immediately east, capped at two.
    A step emits zero iff the target is one for d < 2, or zero for d = 2.
    a,b,c mark the positions ending in state >= 1 for each starting state.
    e,f,g similarly mark state 2. Each pass doubles the interval length,
    composing adjacent maps. A sentinel initializes the actual east edge.
    """
    top = 1 << width
    mask = top - 1
    a = b = y | ((1-center) << width)
    c = (y ^ mask) | ((1-center) << width)
    e = ((1-center) & (1-right)) << width
    f, g = y | e, (y ^ mask) | e
    step = 1
    while a != c or b != c:
        aa, ab, ac = a >> step, b >> step, c >> step
        ae, af, ag = e >> step, f >> step, g >> step
        u, v = a ^ b, b ^ c
        a, b, c = (a ^ (aa & u) ^ (ae & v), a ^ (ab & u) ^ (af & v),
                   a ^ (ac & u) ^ (ag & v))
        u, v = e ^ f, f ^ g
        e, f, g = (e ^ (aa & u) ^ (ae & v), e ^ (ab & u) ^ (af & v),
                   e ^ (ac & u) ^ (ag & v))
        step *= 2
    return (a & mask) ^ mask


@lru_cache(maxsize=2)
def west(script: tuple[str, ...]) -> tuple[int, int]:
    """Bit-parallel version of quad_command.program for a finite prefix."""
    x, n = 1, 1

    def push(count: int, control: int, response: int) -> None:
        nonlocal x, n
        for i in reversed(range(count)):
            c, r = (control >> i) & 1, (response >> i) & 1
            x = inverse(x, n, c, r) | (c << n)
            n += 1

    def rewind(ticks: int, edge: int, width: int) -> None:
        nonlocal x, n
        for i in reversed(range(ticks)):
            pair = evolve(edge, i)
            x = inverse(x, n, pair & 1, (pair >> 1) & 1)
        x |= (edge & ((1 << width)-1)) << n
        n += width

    for op in reversed(script):
        push(27, RECOVER, RESPONSE)
        for _ in range(21):
            n -= 1
            x &= (1 << n)-1
            push(10, 509, 0)
        rewind(17, BODY | (STATE_ONE << 14), 14)
        rewind(10, SENSOR, 34)
        push(8, *COMMANDS[op])
    assert n == PERIOD * len(script) + 1
    return x >> 1, n-1


def program(waits: int) -> tuple[str, ...]:
    if waits < 0:
        raise ValueError("the number of extra instructions must be nonnegative")
    return PREFIX + ("keep",)*waits + ("erase",) + ("nand",)*3


@dataclass(frozen=True)
class Trace:
    samples: tuple[int, ...]
    records: tuple[int, ...]
    reloads: tuple[int, ...]
    fires: tuple[int, ...]
    last_tick: int


def run(p: int, q: int, waits: int = 0, *, edit: bool = False,
        slots: tuple[int, int] | None = None) -> Trace:
    """Evolve through the unique decision and two subsequent NAND launches."""
    if p not in (0, 1) or q not in (0, 1) or (edit and not p*q):
        raise ValueError("two input bits are required and the diagnostic uses 11")
    if slots is not None and (edit or not p*q or slots not in ((0,0), (0,1), (1,0), (1,1))):
        raise ValueError("the two-record diagnostic starts from the ordinary 11 run")
    ops = program(waits)
    field, width = west(ops)
    row = field | ((BASE+p+2*q) << (width+6))
    stop = (len(ops)-1)*PERIOD
    decision = (len(PREFIX)+waits)*PERIOD
    stores = {(u+d)*PERIOD: d*PERIOD-7 for u, d, *_ in LINKS}
    loads = {i*PERIOD for _, _, _, i, *_ in LINKS}
    samples, records, reloads, fires = [], [], [], []
    for tick in range(stop+1):
        # Bit index of site 1 in coordinates moving to the right.
        k = width-tick
        if edit and tick == 7616:
            assert row >> (k+1624) & 1
            row ^= 1 << (k+1624)
        if tick % PERIOD == 0:
            assert row >> (k-PERIOD) & ((1 << PERIOD)-1) == block(ops[tick//PERIOD])
            assert row.bit_length() == width+62
        if row >> (k-34) & ((1 << 40)-1) == WATCH:
            fires.append(tick)
        if tick in ANSWERS:
            samples.append(row >> k & 1)
        if tick == 1088:
            assert (row >> (k+1080) & 1, row >> (k+536) & 1) == (p, q)
            if slots is not None:
                row ^= ((1-slots[0]) << (k+1080)) | ((1-slots[1]) << (k+536))
        if tick in stores:
            records.append(row >> (k+stores[tick]-1) & 1)
        if tick in loads:
            assert not (row >> (k+5) & 1)
            reloads.append(row >> (k+6) & 1)
        if tick == decision:
            samples.append(row >> (k+5) & 1)
        row ^= (row >> 1) | (row >> 2)
    if slots is None:
        assert reloads == [samples[2] ^ edit, *samples[3:6]]
        assert all(z == (v ^ link[2]) for z, v, link in zip(records, reloads, LINKS))
    else:
        assert samples[-1] == slots[0]*slots[1]
    assert fires == ([decision] if samples[-1] else [])
    return Trace(tuple(samples), tuple(records), tuple(reloads), tuple(fires), stop)


def source(p: int, q: int) -> tuple[tuple[int, ...], int | None]:
    """Separate compressed replay of the actual five-rule FIFO commands."""
    from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
    pool = Pool()
    result = pool.execute(pool.compile((p, q), GATES), len(GATES)+2)
    assert all(r.phase in (1, 3) for r in result.reports)
    return tuple(int(r.phase == 3) for r in result.reports), result.empty


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--waits", type=int, default=0)
    parser.add_argument("--source", action="store_true", help="replay the independent FIFO")
    args = parser.parse_args()
    for p, q in product((0, 1), repeat=2):
        result = run(p, q, args.waits)
        print(f"{p}{q}", result)
        if args.source:
            samples, empty = source(p, q)
            assert samples == result.samples
            assert bool(result.fires) == (empty is not None)
            print("   FIFO empty command", empty)
    print("11 with diagnostic edit", run(1, 1, args.waits, edit=True))
    for slots in product((0, 1), repeat=2):
        print("11 with slot settings", slots, run(1, 1, args.waits, slots=slots))


if __name__ == "__main__":
    main()
