"""Replay an autonomous chain of two-entry lookups and a repeating reader.

"01 10" selects q then its complement. Each pair is addressed by the bit
written at the preceding lookup. The default left background supplies an
unbounded continuation of "10" lookups. An optional prefix executes remote
writes and timing tests from quad_rhythm.py before the first lookup.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.quad.rhythm import quad_rhythm as rhythm
from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import hidden, word
from research.general.rule30.rule30 import Row


WIDTH, TIME = 2753, 2114
PERIOD = 46*WIDTH
PATH = ('AADADADBDBDBADBDAA', 'DBDDBBBBDBDBADBDAA')
TRACK, RECORD = (rhythm.route(3, path) for path in PATH)
INLET = rhythm.route(1, 'AA') + word(93, 8)
LINE = tuple(0x6CC399999999B30E6666666 >> (2*t) & 3 for t in range(46))
MARK = (word(0x3636CA37C8, 38), word(0x282822D48E8, 42))
Program = tuple[str, ...]


def table(pair: str) -> str:
    if len(pair) != 2 or set(pair) - {'0', '1'}:
        raise ValueError('each table has two binary entries')
    return RECORD[:2688] + pair[0] + RECORD[2689:2735] + pair[1] + RECORD[2736:]


@lru_cache(maxsize=92)
def tile(data: bool, phase: int) -> str:
    return rhythm.route(3, PATH[data], phase)


@lru_cache(maxsize=46)
def road(phase: int) -> str:
    """One period, starting at ray -1 and proceeding toward the left."""
    return ''.join(tile(i % 2 == 0, (phase+2*i) % 46)[::-1] for i in range(46))


@lru_cache(maxsize=32768)
def column(offset: int) -> int:
    return sum(int(road(i)[offset]) << i for i in range(46))


def rewind(raw: str, cut: int, end: int, ticks: int, pairs) -> str:
    """Descending inverse in ray coordinates up to the periodic left tail."""
    a, y = rhythm.key(pairs, ticks)
    phase = (end-ticks) % 46
    future = road(end % 46)
    past = []

    def push(bit):
        nonlocal a, y
        b = int(bit) ^ (y.bit_count() & 1)
        past.append(str(b))
        a, y = hidden.prepend(a, y, ticks, b)

    def earlier(offset):
        z = column(offset % PERIOD)
        return ((z >> phase) | (z << (46-phase))) & ((1 << 46)-1)

    for bit in reversed(raw):
        push(bit)
    # A full 2753-ray tile synchronizes one inverse tick.
    for _ in range(WIDTH*(ticks+1)+1):
        idx = (len(past)-1-cut) % PERIOD
        u, v = earlier(idx), earlier(idx-1)
        if a == rhythm.repeat(u, 46, ticks) and y == rhythm.repeat(u | v, 46, ticks):
            return ''.join(reversed(past))
        push(future[(idx+1) % PERIOD])
    raise AssertionError('missing background synchronization')


def layout(program: Program, pre: rhythm.Program | None = None):
    """Return the source, first lookup ray and first lookup tick."""
    if pre is None:
        return 0, 0, 0
    t = sum(op.time for op in pre)
    door = -13273-WIDTH*((11*t) % 46)
    return door+sum(op.width for op in pre), door-3245, t+2472


@lru_cache(maxsize=32)
def lower(program: Program, pre: rhythm.Program | None = None):
    """The compiler never needs the selector bit or a lookup result."""
    start, first, t = layout(program, pre)
    cut = first-2*WIDTH*len(program)
    t += 2*TIME*len(program)
    raw = ''

    def install(ticks, pairs, header):
        nonlocal raw, cut, t
        raw = rewind(raw, cut, t, ticks, pairs) + header
        cut += len(header)
        t -= ticks

    for pair in reversed(program):
        data = table(pair)
        install(TIME, LINE, TRACK)
        install(TIME, LINE, data)
    if pre is not None:
        install(TIME, LINE, TRACK)
        install(358, LINE[8:] + LINE[:8], INLET)
        for op in reversed(pre):
            if isinstance(op, rhythm.Test):
                field = rhythm.TILE + ''.join(rhythm.FIELDS[int(b)] for b in op.bits)
                install(op.time-1, rhythm.clock(42), field + rhythm.CHANNEL)
                install(1, (1,), '10')
            else:
                install(737, rhythm.clock(12), rhythm.ADAPTER)
                install(7, (3, 0, 3, 0, 3, 2, 1), word(7, 8))
                install(op.distance//2, (2, 1), '01'+str(op.bit)+'0'*(op.distance-1))
    assert t == 0 and cut == start
    lo = cut-len(raw)
    idx = -lo % PERIOD
    return raw, lo, road(0)[idx:]+road(0)[:idx]


def initial(program: Program, q: int, pre: rhythm.Program | None = None) -> Row:
    if q not in (0, 1):
        raise ValueError('expected a single binary selector')
    low, lo, left = lower(program, pre)
    head = MARK[q].ljust(42, '0') if pre is None else word(0x7D56 | q, 20)
    return Row(low+head, lo, left, '0')


def expected(program: Program, q: int, copies: int, pre: rhythm.Program | None,
             edit: tuple[int, str] | None):
    """The edit, if present, flips a single site after observing that tick."""
    if copies < 0:
        raise ValueError('negative number of additional lookups')
    start, j, t = layout(program, pre)
    checks = []
    flip = None

    def check(stamp, ray, bits):
        checks.append((stamp, stamp+ray, bits))

    if pre is not None:
        h = 0
        for op in pre:
            check(h, start, str(q)+'1')
            if isinstance(op, rhythm.Read):
                check(h, start-op.distance, str(op.bit))
                q ^= op.bit
                check(h+op.distance//2, start-op.distance, str(q))
            else:
                check(h+1, start-2, str(1-q)+'1')
                q = int(not q and '1' not in op.bits)
            h += op.time
            start -= op.width
        check(h, j+WIDTH, INLET+str(q)+'1')
        check(h+358, j, TRACK+MARK[q][:28])
    for i, pair in enumerate(program + ('10',)*copies):
        check(t, j-WIDTH, table(pair)+MARK[q])
        w = int(pair[q])
        if edit in ((i, 'a'), (i, 'b')):
            offset = int(edit[1] == 'b')
            flip = (t, t+j+(-65, -18)[offset])
            w ^= int(q == offset)
        check(t+TIME, j-2*WIDTH, TRACK+MARK[w])
        if edit == (i, 'write'):
            flip = (t+TIME, t+TIME+j-2748)
            w ^= 1
        q = w
        j -= 2*WIDTH
        t += 2*TIME
    check(t, j-WIDTH, RECORD+MARK[q])
    if edit is not None and flip is None:
        raise ValueError('no matching edit')
    return sorted(checks), flip, q


def replay(program: Program, q: int, copies: int = 2, backend: str = 'auto',
           pre: rhythm.Program | None = None, edit: tuple[int, str] | None = None):
    row = initial(program, q, pre)
    checks, flip, answer = expected(program, q, copies, pre, edit)
    name, values = sample(row, [(t, j, len(s)) for t, j, s in checks],
                          backend, flip=flip)
    for (t, j, want), got in zip(checks, values, strict=True):
        if want != got:
            i = next(i for i in range(len(got)) if want[i] != got[i])
            raise AssertionError((t, j+i, want[i], got[i]))
    return name, answer


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tables', nargs='*', default=['10', '01', '10'])
    parser.add_argument('--q', type=int, choices=(0, 1), default=0)
    parser.add_argument('--pre', help='e.g. "400=1 z000"')
    parser.add_argument('--copies', type=int, default=2)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', nargs=2, metavar=('INDEX', 'a|b|write'),
                        help='diagnostic only, indexed from zero')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        for a, b, q in product('01', repeat=3):
            p = (a+b, '10')
            for tag in (None, 'a', 'b', 'write'):
                edit = (0, tag) if tag else None
                name, out = replay(p, int(q), backend=args.backend, edit=edit)
                picked = int(p[0][int(q)])
                changed = tag in ('write', 'ab'[int(q)])
                assert out == (picked ^ changed ^ 1)
        print(f'Passed eight ordinary and 24 diagnostic orbits using {name}.')
        return
    pre = rhythm.program(args.pre) if args.pre is not None else None
    edit = (int(args.flip[0]), args.flip[1]) if args.flip else None
    p = tuple(args.tables)
    name, out = replay(p, args.q, args.copies, args.backend, pre, edit)
    t = layout(p, pre)[2]+2*TIME*(len(p)+args.copies)
    mode = 'diagnostic' if edit else 'unedited'
    print(f'{mode} orbit using {name}, selector {out} at tick {t}')


if __name__ == '__main__':
    main()
