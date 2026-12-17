"""Drive a persistent timing register from the full U+1=V result.

The ordinary orbit retains all four upper amounts. A separate diagnostic
can flip the comparison cell and change only the lower computation.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.quad.choice import quad_choice as choice
from research.quad.hidden import quad_hidden as hidden
from research.quad.table import quad_table as table
from research.general.orbits.orbits import cone, sample
from research.quad.branch.quad_branch import PRELOAD
from research.quad.rhythm.quad_rhythm import key
from research.general.rule30.rule30 import Row
from research.watch_head.rates.watch_head_rates import SITE, STRIDE, WIDTH, State
from research.watch_head.scale.watch_head_scale import GLYPH, LAUNCH, Input, decode, seed as upper_seed, start

PERIOD = 69*choice.STRIDE
STRIDE_TICKS = 62736640


def meeting(c: Input) -> int:
    return LAUNCH-c.marker


def arrival(c: Input) -> int:
    return meeting(c)+2485


def first_cycle(c: Input) -> int:
    return (392+1792*(c.v//2)) % 2944


def stamp(c: Input, m: int) -> int:
    return arrival(c)+21310*m+2148


def site(m: int) -> int:
    return -1415-6488*m


@lru_cache(maxsize=1)
def left() -> str:
    """One period in outward order, with the first station in phase 0."""
    return ''.join(choice.station(choice.command((), j), (42*j) % 46)[::-1]
                   for j in range(69))


def _out(offset: int, length: int) -> str:
    """Increasing site order below the specified outward offset."""
    r = offset % PERIOD
    return (left()*((r+length+PERIOD-1)//PERIOD))[r:r+length][::-1]


def _pairs(x: int, ticks: int) -> tuple[int, ...]:
    drive = []
    for _ in range(ticks):
        drive.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    return tuple(drive)


def _inverse(raw: str, ticks: int, pairs: tuple[int, ...]) -> str:
    if PRELOAD.is_file():
        drive = ''.join(map(str, pairs))
        result = run([PRELOAD, 'auto'], input=f'{ticks} {drive} {raw}\n',
                     text=True, capture_output=True, check=True)
        _, data = result.stdout.splitlines()
        if len(data) != len(raw):
            raise RuntimeError('short inverse')
        return data
    a, y = key(pairs, ticks)
    data = []
    for bit in reversed(raw):
        b = int(bit) ^ (y.bit_count() & 1)
        data.append(str(b))
        a, y = hidden.prepend(a, y, ticks, b)
    return ''.join(reversed(data))


@lru_cache(maxsize=6)
def seed(c: Input, program: choice.Program = ()) -> Row:
    """Prepare one finite patch with two fixed outward words.

    No branch result is an input to the inverse. The required upper trace
    ends immediately before the meeting. The final 11 inverse ticks at
    the writer use a common 17-bit word padded by zeros.
    """
    if c.source < -c.marker:
        raise ValueError('the lower writer needs V//2 <= (U+1)//2')
    top = upper_seed(c)
    t = meeting(c)
    high = int(cone(top, top.start, top.start+2*t)[::-1], 2)
    drive = _pairs(high, t)
    word = ''.join(choice.station(program[j], (42*j) % 46)
                   for j in reversed(range(len(program))))
    anchor = top.start-3249+choice.STRIDE*6*(arrival(c) % 46)
    pad = 10*arrival(c)+32
    while True:
        raw = _out(len(word), pad) + word
        raw = _inverse(raw, 2114, table.LINE) + table.TRACK
        raw = _inverse(raw, 358, table.LINE[8:]+table.LINE[:8]) + table.INLET
        raw = _inverse(raw, 2, (3, 0)) + '1110'
        raw = _inverse(raw, 11, _pairs(18281+2*c.k, 11))
        raw = _inverse(raw, t, drive)
        lo = top.start-len(raw)
        # Agreement on these initial cells fixes the two seam columns
        # through every inverse step. Below the seam the target is already
        # periodic. Descending inversion gives the same periodic past.
        width = 2*arrival(c)
        if raw[:width] == _out(anchor-lo-width, width):
            extra = (lo-anchor) % PERIOD
            return Row(_out(anchor-lo, extra)+raw+top.data, lo-extra, left(), top.right)
        if pad > (arrival(c)+1)*choice.STRIDE+width:
            raise AssertionError('missing periodic seam')
        pad *= 2


@dataclass(frozen=True)
class Snapshot:
    upper: State
    cycle: int
    fifth: int
    zero: int


def read(row: Row) -> Snapshot:
    """Decode a simultaneous observation using only its finite window."""
    state = decode(row)
    z = row.start+row.data.rfind(GLYPH)+len(GLYPH)
    old = []
    for i in (2, 3):
        j = z+WIDTH*i+SITE
        old.append(next(n for n in range((row.start+len(row.data)-j+STRIDE-1)//STRIDE)
                        if row[j+STRIDE*n]))
    m, phase = divmod(z-start(old[0])-8176-2048*(old[1]//2), 21310)
    if m <= 0 or phase:
        raise ValueError('the two clocks are not aligned')
    j = site(m)
    end = j+1+2*46*m
    if j-12 < row.start or end > row.start+len(row.data):
        raise ValueError('incomplete lower observation')
    x = int(cone(row, j-12, end)[::-1], 2)
    for n in range(m+1):
        if not x & 1 or (x >> 12) & 1:
            return Snapshot(state, m, n, row[j])
        for _ in range(46):
            x ^= (x >> 1) | (x >> 2)
    raise ValueError('no scheduled write in the window')


def _edit(c: Input, tag: str | None):
    if tag is None:
        return None
    edits = {**c.edits(), 'gate': (meeting(c), 0),
             'first': (meeting(c)+10, -6), 'second': (meeting(c)+10, -5)}
    if tag not in edits:
        raise ValueError('unknown intervention')
    return edits[tag]


def replay(c: Input, program: choice.Program = (), stations: int = 3,
           backend: str = 'auto', flip: str | None = None):
    """Check upper operations, full comparison, branch and physical probes."""
    if stations < 0:
        raise ValueError('negative station count')
    row = seed(c, program)
    edit = _edit(c, flip)
    events, launches = [], []

    def check(t, j, bits):
        events.append((t, t+j, str(bits)))

    u = c.state.next()
    v = u.next()
    for t, state in ((0, c.state), (736, u), (1472, v)):
        check(t, start(c.u)-26, ''.join(map(str, state.bits)))
    x = v.bits[0] ^ (flip == 'x')
    y = v.bits[1] ^ (flip == 'y')
    pulse = int(not (x or y))
    check(LAUNCH, c.source-LAUNCH, pulse)
    answer = int(-c.marker == c.source and pulse)
    if flip is None and answer != (u.u == u.v):
        raise AssertionError('full equality')
    t = meeting(c)
    check(t-1, -t, '10'+str(answer))
    check(t, -t, 1-answer)
    answer ^= int(flip == 'gate')
    a, b = c.k ^ (1-answer), answer
    j = -17-t
    check(t+10, j, f'1{a}{b}0')
    q = (a ^ (flip == 'first')) | (b ^ (flip == 'second'))
    check(t+11, j-1, f'0{1-q}')
    check(t+13, j-4, f'{q}1')
    first = j-3249
    waits = 0
    for i in range(stations+1):
        d = choice.command(program, i)
        ray = first-choice.STRIDE*i
        nominal = arrival(c)+choice.TICKS*i
        s = nominal+46*waits
        launches.append((s, q, waits))
        check(s, ray-choice.STRIDE, choice.station(d, 0)+table.MARK[q])
        if i == stations:
            break
        p = int(d[q])
        k = ray-2753
        for h in range(waits+1):
            z = int(h == waits)
            r = nominal+2114+46*h
            check(r, k-41, 1)
            check(r, k-29, 0)
            check(r+3, k-3, 1-z)
            check(r+10, k-3, z)
            check(r+34, k-41, p | (1-z))
            check(r+34, k-29, p & z)
            check(r+35, k-(42, 30)[p], z)
            check(r+41, k-41, 1)
            check(r+41, k-29, 0)
        check(s+4228, k-2748, 1-p)
        q, waits = p, waits+1-p
    events.sort()
    engine, got = sample(row, [(t, i, len(s)) for t, i, s in events],
                         backend, flip=edit)
    for (t, i, want), seen in zip(events, got, strict=True):
        if seen != want:
            k = next(j for j, ab in enumerate(zip(want, seen)) if ab[0] != ab[1])
            raise AssertionError((t, i+k, want[k], seen[k]))
    return engine, launches


def simultaneous(c: Input, backend: str = 'auto', gate_flip: bool = False):
    """Replay the first synchronized visit. This can be a long computation."""
    if not c.k:
        raise ValueError('the comparison must be armed')
    m = first_cycle(c)
    t = stamp(c, m)
    lo = site(m)-12
    top = upper_seed(c)
    width = top.start+len(top.data)+t-lo
    flip = _edit(c, 'gate' if gate_flip else None)
    engine, samples = sample(seed(c), [(t, lo, width)], backend, flip=flip)
    ans = read(Row(samples[0], lo))
    visits, phase = divmod(t, 736)
    if phase or visits % 8 != 1:
        raise AssertionError('incorrect synchronized tick')
    first = c.state.next()
    amounts = tuple(a+b*(visits//4) for a, b in zip(first.amounts, first.rates))
    q = (amounts[2] == amounts[3]) ^ gate_flip
    if ans != Snapshot(State(*amounts, 1), m, m if q else 0, int(not q)):
        raise AssertionError((t, ans, amounts, q))
    return engine, t, ans


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('u', type=int)
    parser.add_argument('v', type=int)
    parser.add_argument('program', nargs='*')
    parser.add_argument('--stations', type=int, default=3)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', choices=('x', 'y', 'gate', 'first', 'second'))
    parser.add_argument('--snapshot', action='store_true')
    args = parser.parse_args()
    try:
        case = Input(args.u, args.v)
        if args.snapshot:
            if args.program or args.flip not in (None, 'gate'):
                parser.error('snapshots use the periodic loop and optional gate flip')
            name, tick, result = simultaneous(case, args.backend, args.flip == 'gate')
            print(name, tick, result)
        else:
            name, trace = replay(case, tuple(args.program), args.stations, args.backend, args.flip)
            print(name, 'diagnostic' if args.flip else 'ordinary')
            print('tick    selector    waits')
            for tick, q, count in trace:
                print(f'{tick:6} {q:10} {count:8}')
    except ValueError as ex:
        parser.error(str(ex))
