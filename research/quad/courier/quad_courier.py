"""A one-bit accumulator whose literal output drives the next instruction.

Each 48-ray instruction gives three bits b,c,d. Its 33-tick update is
q := b XOR (c OR (d XOR q)). Two independent trigger cells initialize
q with NOR. A periodic track then carries the final answer indefinitely.
Construction at time zero uses inverse scans with a dummy input.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import hidden, word
from research.quad.transfer.quad_transfer import path
from research.general.rule30.rule30 import Row, binary

MARK = 0x29C0462E1BF
WIDTH = 562
PERIOD = 23*WIDTH
TICKS = 424


def marker(q: int) -> int:
    return MARK | q << 45


def pairs(x: int, t: int):
    for _ in range(t):
        yield x & 3
        x = hidden.evolve(x, 1)


@lru_cache(46)
def tile(phase: int) -> str:
    return path(22, phase, 'DDADADDD', (18, 13, 166, 12, 185, 12, 9, 9))


@lru_cache(46)
def road(phase: int) -> str:
    """Outward from site -1 at the specified phase of the periodic track."""
    return ''.join(tile((phase + 36*i) % 46)[::-1] for i in range(23))


def invert(bits: str, pair: int) -> tuple[str, int]:
    """Invert one step in decreasing ray order with the upper two sites given."""
    raw = []
    for value in bits:
        x = int(value) ^ int(pair != 0)
        raw.append(str(x))
        pair = x | ((pair & 1) << 1)
    return ''.join(raw), pair


@lru_cache(8)
def instruction(op: str) -> int:
    """Prepare d at the target and b,c at its post-write gate."""
    b, c, d = map(int, op)
    low, _ = invert(f'{MARK:045b}', b | c << 1)
    data = f'{d}{c}{b}' + low
    for pair in reversed(list(pairs(marker(0), 32))):
        data, _ = invert(data, pair)
    return int(data, 2)


def trigger(a: int, b: int) -> int:
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError('expected binary controls')
    low, _ = invert(f'{MARK:045b}', 1)
    return int(low, 2) | 1 << 45 | a << 46 | b << 47


def evaluate(op: str, q: int) -> int:
    b, c, d = map(int, op)
    return b ^ (c | (d ^ q))


def program(bits: str) -> list[str]:
    if len(binary(bits)) % 3:
        raise ValueError('expected triples bcd')
    ops = [bits[i:i+3] for i in range(0, len(bits), 3)]
    if len(ops) % 2 == 0:
        ops.append('000')
    return ops


def origin(n: int) -> int:
    return -514*n - 3934


def rewind(bits: str, edge: int, t: int, pair: int) -> str:
    """Undo tick t, extending into the periodic left tail up to synchronization."""
    raw, u = invert(bits, pair)
    future, past = road(t % 46), road((t-1) % 46)
    for _ in range(WIDTH+16):
        i = -edge + len(raw)
        expected = int(past[(i-1) % PERIOD]) | int(past[(i-2) % PERIOD]) << 1
        if u == expected:
            return raw
        bit = int(future[i % PERIOD]) ^ int(u != 0)
        raw += str(bit)
        u = bit | ((u & 1) << 1)
    raise AssertionError('inverse did not synchronize on the periodic track')


def initial(bits: str, a: int, b: int) -> Row:
    ops = program(bits)
    n = len(ops)
    j = origin(n)
    t = 1 + 33*n
    edge = j - 48*n
    assert edge == -WIDTH*(n+7) and (t + 36*(n+7)) % 46 == 0
    raw = ''
    for op in reversed(ops):
        code = instruction(op)
        for u in reversed(list(pairs(code | marker(0) << 48, 33))):
            raw = rewind(raw, edge, t, u)
            t -= 1
        edge += 48
        raw = f'{code:048b}' + raw
    assert t == 1 and edge == j
    control = trigger(a, b)
    raw = rewind(raw, edge, 1, control & 3)
    start = j - len(raw)
    off = (-start) % PERIOD
    left = road(0)
    return Row(raw[::-1] + word(control, 48), start, left[off:]+left[:off], '0')


def observations(bits: str, a: int, b: int, copies: int):
    ops = program(bits)
    j, t = origin(len(ops)), 1
    q = 1 ^ (a | b)
    yield 0, j+46, f'{a}{b}'
    for op in ops:
        bias, block, data = map(int, op)
        yield t, t+j, word(marker(q), 46)
        yield t, t+j-48, word(instruction(op), 48)
        yield t+31, t+j+30, f'{data}0{q}'
        yield t+32, t+j+29, f'{bias}{block}{data ^ q}'
        q = evaluate(op, q)
        j -= 48
        t += 33
    for i in range(copies+1):
        yield t, t+j, word(marker(q), 46)
        yield t, t+j-WIDTH, tile(0)
        yield t+31, t+j+30, f'10{q}'
        yield t+32, t+j+31, str(1-q)
        if i < copies:
            for s in (1, 199, 390, TICKS):
                yield t+s, t+s+j-2*WIDTH, tile((36+s) % 46)
        t += TICKS
        j -= WIDTH


def replay(bits: str, a: int, b: int, copies: int = 5, backend: str = 'auto'):
    x = initial(bits, a, b)
    ops = program(bits)
    expected = sorted(observations(bits, a, b, copies))
    name, actual = sample(x, [(t, i, len(w)) for t, i, w in expected], backend)
    answers = []
    for (t, i, value), received in zip(expected, actual, strict=True):
        if value != received:
            raise AssertionError((bits, a, b, t, i, value, received))
        if len(value) == 46:
            answers.append(received[-1])
    n = len(ops)
    return name, ''.join(answers[:n+1]), ''.join(answers[n+1:])


def check(backend: str = 'auto') -> None:
    words = [f'{v:03b}' for v in range(8)]
    cases = 0
    for bits in ['', *words, ''.join(words), '101001100000'*3]:
        for a, b in product((0, 1), repeat=2):
            method, registers, carried = replay(bits, a, b, 7, backend)
            assert carried == registers[-1]*7
            cases += 1
    print(f'Passed {cases} autonomous orbits using {method}.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='?', default='001000011100001')
    parser.add_argument('--inputs', choices=('00', '01', '10', '11'), default='00')
    parser.add_argument('--copies', type=int, default=5)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    if args.copies < 0:
        parser.error('the number of track crossings must be nonnegative')
    a, b = map(int, args.inputs)
    name, registers, carried = replay(args.bits, a, b, args.copies, args.backend)
    ops = program(args.bits)
    print(f'{name}, trigger {a} NOR {b} = {registers[0]}')
    print('gate  bcd  input  write  output')
    for i, op in enumerate(ops):
        w = int(registers[i]) ^ int(op[2])
        print(f'{i:4}  {op}  {registers[i]:>5}  {w:5}  {registers[i+1]:>6}')
    print(f'Later track readings {carried}')


if __name__ == '__main__':
    main()
