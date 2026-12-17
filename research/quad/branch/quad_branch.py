"""Arithmetic zero tests, two-entry lookups and arithmetic feedback.

A lookup is a binary pair such as 01. A comparison such as c:inc,t10,dec
initializes the timing counter with the incoming bit, runs the listed tally
operations, and emits 1 iff the final count is zero. The count must be
nonnegative at the final comparison. Use c alone for an empty list.
"""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from functools import lru_cache
from pathlib import Path
from subprocess import run

from research.quad.rhythm import quad_rhythm as rhythm
from research.quad.table import quad_table as table
from research.quad.tally import quad_tally as tally
from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import word
from research.general.rule30.rule30 import Row

HEADER = rhythm.route(3, 'AADADA')
Program = tuple[str | tally.Program, ...]


def program(text: str) -> Program:
    def parse(token):
        if token == 'c':
            return ()
        if token.startswith('c:'):
            ops = tuple(token[2:].split(','))
            for op in ops:
                tally.pair(op)
            return ops
        table.table(token)
        return token
    return tuple(map(parse, text.split()))


def ticks(op: str | tally.Program) -> int:
    return 4228 if isinstance(op, str) else 5156+3864*len(op)


def width(op: str | tally.Program) -> int:
    return 5506 if isinstance(op, str) else 6766+5048*len(op)


def layout(gs: Program, pre: rhythm.Program = ()):
    total = 2472+sum(g.time for g in pre)+sum(map(ticks, gs))
    last = -2753*((11*total) % 46)
    first = last + sum(map(width, gs))
    return first+3245+sum(g.width for g in pre), first, last, total


@lru_cache(maxsize=6)
def phase32(name):
    return rhythm.route(3, tally.ROUTES[name], 32)


PRELOAD = REPO_ROOT.joinpath('preload_fast')


def _outside(phase: int, offset: int, count: int) -> str:
    row = table.road(phase % 46)
    start = offset % len(row)
    block = row*((start+count+len(row)-1)//len(row))
    return block[start:start+count][::-1]


def rewind(raw: str, cut: int, end: int, steps: int, pairs: tuple[int, ...]) -> str:
    """Invert a finite interval and certify synchronization with the tail.

    A match on the lowest 2*steps initial rays covers their first two
    columns up to the last inverse step. The matching target below and
    those two columns force every earlier site by descending inversion.
    """
    if not PRELOAD.is_file():
        return table.rewind(raw, cut, end, steps, pairs)
    rail = ''.join(map(str, pairs))
    offset = len(raw)-cut
    pad = 10*steps+32
    while pad <= 2*(table.WIDTH*(steps+1)+2*steps):
        target = _outside(end, offset, pad) + raw
        invocation = run([PRELOAD, 'auto'], input=f'{steps} {rail} {target}\n',
                         text=True, capture_output=True, check=True)
        _, past = invocation.stdout.splitlines()
        if len(past) != len(target):
            raise RuntimeError('incomplete output from preload_fast')
        expected = _outside(end-steps, offset, pad)
        if past[:2*steps] == expected[:2*steps]:
            common = next((i for i, (a, b) in enumerate(zip(past, expected)) if a != b), pad)
            return past[common:]
        pad *= 2
    raise AssertionError('failure to synchronize with comparison background')


@lru_cache(maxsize=16)
def lower(gs: Program, pre: rhythm.Program):
    """The compiler accepts no initial bit or future count."""
    start, _, cut, t = layout(gs, pre)
    raw = ''

    def install(steps, pairs, bits):
        nonlocal cut, raw, t
        raw = rewind(raw, cut, t, steps, pairs) + bits
        cut += len(bits)
        t -= steps

    def socket():
        install(table.TIME, table.LINE, table.TRACK)
        install(358, table.LINE[8:]+table.LINE[:8], table.INLET)

    for op in reversed(gs):
        if isinstance(op, str):
            install(table.TIME, table.LINE, table.TRACK)
            install(table.TIME, table.LINE, table.table(op))
        else:
            socket()
            install(2, (3, 0), '111')
            cards = ''.join(phase32(c) for cmd in reversed(op) for c in reversed(tally.pair(cmd)))
            install(2682+3864*len(op), table.LINE[30:]+table.LINE[:30], cards+phase32('gain')+HEADER)
    socket()
    for op in reversed(pre):
        if isinstance(op, rhythm.Test):
            field = rhythm.TILE+''.join(rhythm.FIELDS[int(b)] for b in op.bits)
            install(op.time-1, rhythm.clock(42), field+rhythm.CHANNEL)
            install(1, (1,), '10')
        else:
            install(737, rhythm.clock(12), rhythm.ADAPTER)
            install(7, (3, 0, 3, 0, 3, 2, 1), word(7, 8))
            install(op.distance//2, (2, 1), '01'+str(op.bit)+'0'*(op.distance-1))
    assert t == 0 and cut == start
    lo = start-len(raw)
    r = -lo % table.PERIOD
    return raw, lo, table.road(0)[r:]+table.road(0)[:r]


def initial(gs: Program, q: int, pre: rhythm.Program = ()) -> Row:
    if q not in (0, 1):
        raise ValueError('expected one selector bit')
    x, lo, left = lower(gs, pre)
    return Row(x+word(0x7D56 | q, 20), lo, left, '0')


def replay(gs: Program, q: int, pre: rhythm.Program = (), copies: int = 2,
           edit: tuple[int, str] | None = None, backend: str = 'auto'):
    """Observe the physical decisions, addresses, writes and following launch."""
    if copies < 0:
        raise ValueError('negative number of additional lookups')
    source, first, last, total = layout(gs, pre)
    x = initial(gs, q, pre)
    events, decisions, flip = [], [], None

    def watch(t, j, bits):
        events.append((t, j+t, str(bits)))

    t, j = 0, source
    for op in pre:
        watch(t, j, str(q)+'1')
        if isinstance(op, rhythm.Read):
            watch(t, j-op.distance, op.bit)
            q ^= op.bit
            watch(t+op.distance//2, j-op.distance, q)
        else:
            q = int(not q and '1' not in op.bits)
        t, j = t+op.time, j-op.width
    watch(t, j, str(q)+'1')
    t, j = t+2472, j-3245
    assert j == first
    decisions.append(q)
    for i, op in enumerate(gs+('10',)*copies):
        action = edit[1] if edit and edit[0] == i else None
        watch(t, j, table.MARK[q])
        if isinstance(op, str):
            watch(t, j-2753, table.table(op))
            v = int(op[q])
            if action in ('a', 'b'):
                flip = t, t+j-(65 if action == 'a' else 18)
                v ^= int(action == 'ab'[q])
            watch(t+2114, j-2748, v)
            if action == 'write':
                flip = t+2114, t+2114+j-2748
                v ^= 1
            q = v
        else:
            start = t+750+23*q
            watch(t, j-994, HEADER)
            watch(start, j-994, tally.MARK[q])
            watch(start, j-3518, tally.card('gain', q))
            n, base, k = q, t+2682, j-3518
            for cmd in op:
                watch(base+46*n, k, tally.MARK[0])
                one, two = tally.pair(cmd)
                if one != 'spend' and n >= 0:
                    a, b = map(int, one)
                    for r in range(n+1):
                        z, s = int(r == n), base+46*r
                        watch(s, k-1380, f'{b}{a}')
                        watch(s+2, k-3, f'{z}1')
                        watch(s+1081, k-1380, f'{b ^ (1-z)}{a ^ z}')
                        watch(s+1082, k-1381, a & (b ^ z))
                n += (one == '00' and two == 'gain') - (one == 'spend')
                base, k = base+3864, k-5048
            if n < 0:
                raise ValueError('negative count at terminal comparison')
            watch(base+46*n, k, tally.MARK[0])
            q = int(n == 0)
            watch(base+2, k-3, f'{q}1')
            if action == 'zero':
                flip = base+2, base+2+k-3
                q ^= 1
        j -= width(op)
        t += ticks(op)
        decisions.append(q)
    assert (j, t) == (last-5506*copies, total+4228*copies)
    watch(t, j, table.MARK[q])
    if edit is not None and flip is None:
        raise ValueError('invalid intervention')
    events.sort()
    windows = [(t, i, len(bits)) for t, i, bits in events]
    name, got = sample(x, windows, backend, flip=flip)
    for (t, i, bits), seen in zip(events, got, strict=True):
        if seen != bits:
            raise AssertionError((t, i-t, bits[:70], seen[:70]))
    return name, decisions


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--bit', type=int, default=0)
    parser.add_argument('--pre', default='')
    parser.add_argument('--copies', type=int, default=2)
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    engine, trace = replay(program(' '.join(args.ops)), args.bit, rhythm.program(args.pre),
                           args.copies, backend=args.backend)
    print(f'{engine}   ' + ' '.join(map(str, trace)))
