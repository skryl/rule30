"""Check every pass of a phase-zero eight-rule launch on ordinary Rule 30.

The raw six-cell listener runs at every simulated tick. Only the later tape
observations use the exact inverse-prefix shortcut. The interpreter supplies
a comparison after the orbit has been read. It never drives the orbit.
"""
from argparse import ArgumentParser
from itertools import islice

from research.general.grid_wire.grid_wire import run
from research.general.ring_scan.ring_scan import passes, text
from research.track.beacon_growth.track_beacon_growth import X_PAIR, Y_PAIR
from research.track.spool.track_spool import epoch

ALARM = '001001'
LOAD = (-22, -15, -8, -1, 5, 9, 10, 11, 12, 13, 14, 15)
Y_PINS = tuple({2: 6, 14: 8, 23: 14, 30: 15, 39: 16}.get(i, 21+i) for i in range(48))
X_PINS = tuple({0: 13, 9: 17, 16: 22, 25: 35}.get(i, 51+i) for i in range(32))


def seed(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError('Use two bits')
    q = 33 + 16*a + 256*b
    return lambda j: int(j % 7 != 6) if j <= 0 else (q >> (j-1)) & 1


def cone(a, b, ticks, cut=False, west=-22, east=82):
    """The optional diagnostic changes only site 6 at tick 7."""
    if cut and not (a and b):
        raise ValueError('The diagnostic starts on 11')
    row = next(run(seed(a, b), ticks, west, east))
    for tick in range(ticks + 1):
        if tick == 7 and cut:
            row = row.replace(6, 0)
        yield row
        if tick < ticks:
            row = row.step()


def first_hit(a, b, ticks=100, cut=False):
    return next((t for t, r in enumerate(cone(a, b, ticks, cut))
                 if text(r[i] for i in range(-1, 5)) == ALARM), None)


def early(a, b, cut=False):
    for t, r in enumerate(cone(a, b, 37, cut)):
        if t == 0:
            yield text(r[i] for i in LOAD), 4*r[16]
        if t == 7:
            y = text(r[i] for i in Y_PINS)
            yield y[:12]*r[6] + y[12:]*r[8], 4*r[3]
        if t == 37:
            yield text(r[i] for i in X_PINS)*r[13], 4*r[26]


def material(a, b, width, cut=False):
    """Finite ray prefix of the actual row seven ticks after installation."""
    if width < 15:
        raise ValueError('Need the full launch area')
    return next(islice(cone(a, b, 7, cut, 20-width+1, 20), 7, None)).read(20, width)


def width(n, y):
    return 96 + 1344*n*(1+int(y))


def pins(n, y):
    block = Y_PAIR if y else X_PAIR
    for i in range(n):
        offset = 48*i if y else 48*(i//2) + 14 + 16*(i % 2)
        for j, b in enumerate(block):
            yield 28*(offset+j) + (86 if b == '1' else (84 if y else 73))


def bank(a, b, n, y, cut=False):
    """Equivalent prefix at absolute date 2^width - (4 + y)."""
    if n < 1:
        raise ValueError('Use at least one pair')
    return passes(material(a, b, width(n, y), cut), 11+int(y))


def late(a, b, n, y, cut=False):
    r = bank(a, b, n, y, cut)
    return text(r[i] for i in pins(n, y)), r[58], 4*r[14 if y else 19]


def reading(a, b, cut=False):
    for t, config in zip((0, 7, 37), early(a, b, cut)):
        yield str(t), config
    m = 1
    while True:
        n, y = 2 << (m//2), bool(m % 2)
        word, flag, phase = late(a, b, n, y, cut)
        yield f'2^{width(n, y)}-{4+int(y)}', (word*flag, phase)
        m += 1


def compare(a, b, count, cut=False):
    tape, phase = '0000' + str(a) + str(b) + '000000', 0
    for k, (t, cfg) in enumerate(islice(reading(a, b, cut), count)):
        if cut and k == 1:
            # This comparison run starts the 01 branch at its first Y row.
            tape, phase = epoch('000001000000', 0)
        if cfg != (tape, phase):
            raise AssertionError((k, t, cfg, (tape, phase)))
        yield k, t, tape, phase
        tape, phase = epoch(tape, phase)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('inputs', choices=('00', '01', '10', '11'))
    p.add_argument('--cut', action='store_true')
    p.add_argument('--count', type=int, default=9)
    args = p.parse_args()
    if not 1 <= args.count <= 18 or (args.cut and args.inputs != '11'):
        p.error('Use 1 to 18 observations and apply --cut only to 11')
    a, b = map(int, args.inputs)
    h = first_hit(a, b, cut=args.cut)
    print('First 001001 at -1..4', h if h is not None else 'absent through tick 100')
    print('Pass   Tick               Phase     Length   Data prefix')
    for k, t, tape, phase in compare(a, b, args.count, args.cut):
        print(f'{k:4}   {t:18} {phase:5} {len(tape):10}   {tape[:40] or "empty"}')


if __name__ == '__main__':
    main()
