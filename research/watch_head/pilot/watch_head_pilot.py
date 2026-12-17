"""An independent 13-phase clock on a period-two Rule 30 carry train."""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

P = 32
TAIL = f'{0x67ed771fce0944681cc7dbab09da122a6792:0143b}'[::-1]
BASE = Row('1010000', 0, '0', TAIL)
FLAT = Row('', 0, '0', '10')
PINS = (44, 23, 11, 66, 45, 33, 12, 67, 55, 34, 22, 16, 56)
DISPLAY = (31, 23, 18, 4, 13, 27, 17, 12, 1, 16, 30, 0, 8)


def delay(i: int) -> int:
    return 2*((10*i) % 13)


def stop(s: int) -> int:
    return 7+((33*(P*s+1)) % 143)


@lru_cache(maxsize=6)
def seed(s: int, backend: str = 'auto') -> Row:
    """Install the complete finite patch for strobe s."""
    if s < 0:
        raise ValueError('negative strobe')
    t = P*s+1
    width = 2*t+stop(s)
    _, (data,) = sample(BASE, [(t, -t, width)], backend)
    return Row(data, -2*t, '0', TAIL)


def panel(s: int) -> Row:
    """Only sites 0 and above. This does not prepare the lower register."""
    if s < 0:
        raise ValueError('negative strobe')
    n = (P*s+1) % 26
    end = stop(s)
    x = int(cone(BASE, 0, end+2*n)[::-1], 2)
    for _ in range(n):
        x ^= (x >> 1) | (x >> 2)
    return Row(f'{x & ((1 << end)-1):0{end}b}'[::-1], 0, '0', TAIL)


def marker(row: Row, t: int = 0) -> int:
    """Read a snapshot at displacement t from five consecutive cells."""
    return DISPLAY.index(int(cone(row, t+7, t+12)[::-1], 2))


def held(row: Row, t: int = 0) -> tuple[bool, ...]:
    return tuple(not (row[t+j+1] or row[t+j+2]) for j in PINS)


def project(row: Row) -> Row:
    """Replace the moving upper half with the alternating reference."""
    return Row(cone(row, row.start, 0), row.start, '0', '01')


def replay(s: int = 0, steps: int = 26, backend: str = 'auto'):
    if steps < 0:
        raise ValueError('negative step count')
    x = seed(s, backend)
    events = []
    for k in range(steps+1):
        t = P*k
        events.append((t, t, 150, k, 'phase'))
        events.append((t+1, t+1, 68, k, 'pins'))
        for i in range(13):
            at = t+delay(i)
            events.append((at, at+2, 1, k, i))
    events.sort(key=lambda z: z[0])
    name, data = sample(x, [z[:3] for z in events], backend)
    phases, raw = [], {}
    for (t, _, _, k, tag), bits in zip(events, data, strict=True):
        expected = (s+k) % 13
        if tag == 'phase':
            if bits != cone(panel(s+k), 0, 150):
                raise AssertionError((t, 'wrong upper panel'))
            row = raw[k] = Row(bits)
            actual = marker(row)
            if actual != expected or row[2] != (expected == 0):
                raise AssertionError((t, actual, expected))
            phases.append(actual)
        elif tag == 'pins':
            before = raw[k]
            got = tuple(int(bits[j]) == before[j] for j in PINS)
            if got != held(before) or got != tuple(i == expected for i in range(13)):
                raise AssertionError((t, 'pin', got))
        elif int(bits) != int(tag == expected):
            raise AssertionError((t, 'serial', tag, bits))
    return name, phases


def compare(s: int, ticks: int, width: int = 64, backend: str = 'auto'):
    """Compare both physical exteriors at every tick, including between strobes."""
    if ticks < 0 or width <= 0:
        raise ValueError('supply nonnegative ticks and a positive width')
    x = seed(s, backend)
    y = project(x)
    windows = [(t, t-width, width+1) for t in range(ticks+1)]
    name, actual = sample(x, windows, backend)
    _, reference = sample(y, windows, backend)
    if actual != reference:
        raise AssertionError('hidden odd drive leaked into lower region')
    return name


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('strobe', type=int, nargs='?', default=0)
    parser.add_argument('--steps', type=int, default=13)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    device, phases = replay(args.strobe, args.steps, args.backend)
    print(device)
    print(' tick   phase   ray 2   held ray   pulse delay')
    for k, i in enumerate(phases):
        print(f'{k*P:5} {i:7} {int(i == 0):7} {PINS[i]:10} {delay(i):13}')
