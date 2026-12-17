"""Select and update one of n+1 four-bit records on an ordinary Rule 30 orbit.

Use a signed quad_tally instruction list. Supply the table in increasing
address order. Two stationary columns suffice for the readout. Additional
local samples independently check the moving gate sequence.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from subprocess import run
from tempfile import TemporaryFile

from research.general.orbits import orbits
from research.quad.tally import quad_tally as tally
from research.quad.threshold import quad_threshold as threshold

SITE = threshold.SITE
GATE = -1561
LAG = 4946


@dataclass(frozen=True)
class Record:
    a: int
    b: int
    c: int
    d: int

    @classmethod
    def parse(cls, bits: str) -> Record:
        if len(bits) != 4 or set(bits) - {'0', '1'}:
            raise ValueError('expected four binary digits per record')
        return cls(*map(int, bits))

    def control(self) -> int:
        return int(not (self.a or self.b))

    def value(self) -> int:
        return self.c & (self.d ^ (1-self.control()))

    def task(self) -> tally.Program:
        return (f's{self.a}{self.b}', f't{self.c}{self.d}',
                f's{1-self.a}{self.b}', f's{1-self.b}0', 'dec')

    def page(self) -> tally.Program:
        return (threshold.PAUSE,)*23 + self.task() + (threshold.PAUSE,)*18


def code(ops: tally.Program, memory: tuple[Record, ...]) -> tally.Program:
    if len(memory) != len(ops)+1:
        raise ValueError('use one more record than the number of address operations')
    for op in ops:
        tally.pair(op)
    return (tuple(op for op in ops for _ in range(1184)) + ('dec',)*594 +
            (threshold.PAUSE,)*(11*len(ops)+6) +
            tuple(op for r in reversed(memory) for op in r.page()))


def display(r: Record, t: int, u: int, flip: bool = False):
    """Expected gate events, for checking the physical trace only."""
    if flip and (r.a, r.b) != (0, 1):
        raise ValueError('the intervention requires a selected 01 control pair')
    q = r.control() ^ int(flip)
    yield t, u-1457, r.a
    yield t, u-1458, r.b
    yield t+1035, u-422, r.a
    yield t+1035, u-423, 1-r.b
    yield t+1102, u-388, q
    if not flip:
        yield t+3864, u-2641, r.c
        yield t+3864, u-2642, r.d
        yield t+3866, u-1263, 1-q
    yield t+4945, u-1560, r.c ^ (1-q)
    yield t+4945, u-1561, r.d ^ q
    yield t+4946, u-1561, r.c & (r.d ^ (1-q))


def trace(raw: str, events: list[tuple[int, int, int]], backend: str,
          flip: tuple[int, int] | None = None):
    """Every sample on both stationary sites, plus a few validation cells."""
    extent = len(raw)//2
    end = extent-(SITE-GATE)
    left = SITE-extent
    args = [orbits.EXE, backend]
    if flip is not None:
        t, x = flip
        args.extend(['--flip', str(t), str(x-left-t)])
    events = sorted(events)
    if not orbits.EXE.is_file():
        raise RuntimeError('build orbit_fast for the full table replay')
    with TemporaryFile('w+t') as request:
        request.write(raw+'\n')
        k = 0
        for t in range(end+1):
            request.write(f'{t} {extent-t} 1\n{t} {end-t} 1\n')
            while k < len(events) and events[k][0] == t:
                request.write(f'{t} {events[k][1]-left-t} 1\n')
                k += 1
        assert k == len(events)
        request.seek(0)
        result = run(args, stdin=request, capture_output=True, check=True)
    name, _, data = result.stdout.partition(b'\n')
    data = data.replace(b'\n', b'')
    if len(data) != 2*(end+1)+len(events):
        raise RuntimeError('incomplete output from orbit_fast')
    pieces, last = [], 0
    for i, (t, x, b) in enumerate(events):
        pos = 2*(t+1)+i
        assert data[pos] == 48+b, (t, x, b, data[pos]-48)
        pieces.append(data[last:pos])
        last = pos+1
    pieces.append(data[last:])
    data = b''.join(pieces)
    return name.decode(), data[::2].decode(), data[1::2].decode()


def observe(column: str, gate: str):
    """The detector itself only needs the first strobe and its fixed delay."""
    t = column.find(threshold.PATTERN)
    if t < 0:
        return None, None
    return t, int(gate[t+LAG])


def replay(ops: tally.Program, memory: tuple[Record, ...],
           backend: str = 'auto', flip: bool = False):
    word = code(ops, memory)
    ticks = 3864*len(word)
    raw = threshold.cone(word, 34+SITE-GATE)
    left = SITE-len(raw)//2
    for e, r in enumerate(memory):
        j = 14+1184*len(word)-5048*(len(word)-46*e-23)
        for k, b in zip((1379, 1380, 6427, 6428), (r.a, r.b, r.c, r.d)):
            assert int(raw[j-k-left]) == b
    d = -threshold.total(ops)
    if flip and d < 0:
        raise ValueError('no selected record to edit')
    t = ticks-116196-232208*d
    events = []
    for e in range(d, -1, -1):
        shift = 46 if flip and e < d else 0
        events.extend(display(memory[e], t+177744*(d-e)+shift,
                              -54464*(d-e)+shift, flip and e == d))
    action = (t+1035, -423) if flip else None
    engine, column, gate = trace(raw, events, backend, action)
    first, bit = observe(column, gate)
    expected = (memory[d].c & (memory[d].d ^ (1-memory[d].control()) ^ int(flip))
                if d >= 0 else None)
    assert first == (t if d >= 0 else None) and bit == expected, (first, bit, t, expected)
    return dict(backend=engine, slots=len(word), address=d if d >= 0 else None, first=first,
                read_tick=None if first is None else first+LAG, result=bit, last_tick=ticks+34,
                checked_records=max(0, d+1), intervention=action)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--memory', nargs='+', required=True)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', action='store_true', help='diagnostic change at the selected write')
    args = parser.parse_args()
    print(replay(tuple(args.ops), tuple(map(Record.parse, args.memory)), args.backend, args.flip))


if __name__ == '__main__':
    main()
