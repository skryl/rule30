"""Read a signed address and its NOR result at a single ordinary site.

The direct readout consumes one column from tick zero. The formula for the
expected time appears only in replay checks and the optional intervention.
"""

from __future__ import annotations

import argparse
from subprocess import run
from tempfile import TemporaryFile

from research.general.orbits import orbits
from research.quad.fetch import quad_fetch as fetch
from research.quad.tally import quad_tally as tally
from research.quad.threshold import quad_threshold as threshold

SITE = -1757
PULSE = '100011111010'
NEXT = (
    (0, 2, 3, 4, 0, 2, 2, 2, 2, 10, 3, 12),
    (1, 1, 1, 1, 5, 6, 7, 8, 9, 1, 11, 1),
)


def receive(column):
    """Consume bits until the first answer, using only a prefix state."""
    state = 0
    for bit in column:
        if state == 12:
            return int(bit)
        state = NEXT[int(bit)][state]
    return None


def record(bits: str) -> fetch.Record:
    return fetch.Record.parse(bits+'11')


def first(column: str):
    """Report the bit following the first complete pulse, if available."""
    start = column.find(PULSE)
    if start < 0:
        return None, None
    pos = start+len(PULSE)
    return start, int(column[pos]) if pos < len(column) else None


def cone(word: tally.Program, extra: int = 34):
    """Exact initial light cone of SITE up through tick 3864L + extra."""
    raw = threshold.cone(word, extra+threshold.SITE-SITE)
    return raw[:2*(3864*len(word)+extra)+1]


def trace(raw: str, backend: str, flip: tuple[int, int] | None = None):
    """Sample only SITE, at every tick of the ordinary diagram."""
    if backend == 'python':
        if flip is not None:
            raise ValueError('use the native runner for a diagnostic change')
        return threshold.trace(raw, backend)
    if not orbits.EXE.is_file():
        raise RuntimeError('build orbit_fast for the full replay')
    n = len(raw)//2
    args = [orbits.EXE, backend]
    if flip:
        t, k = flip
        args.extend(['--flip', str(t), str(k-SITE+n-t)])
    with TemporaryFile('w+t') as request:
        request.write(raw+'\n')
        for t in range(n+1):
            request.write(f'{t} {n-t} 1\n')
        request.seek(0)
        result = run(args, stdin=request, capture_output=True, check=True)
    name, _, data = result.stdout.partition(b'\n')
    column = data.replace(b'\n', b'')
    if len(column) != n+1:
        raise RuntimeError('incomplete output from orbit_fast')
    return name.decode(), column.decode()


def replay(ops: tally.Program, pairs: tuple[str, ...],
           backend: str = 'auto', flip: bool = False):
    memory = tuple(map(record, pairs))
    word = fetch.code(ops, memory)
    d = -threshold.total(ops)
    t = 3864*len(word)-116196-232208*d
    if flip and (d < 0 or pairs[d] != '01'):
        raise ValueError('the diagnostic requires a selected 01 control pair')
    action = (t+1035, -423) if flip else None
    name, column = trace(cone(word), backend, action)
    start, value = first(column)
    assert receive(column) == value
    if d >= 0:
        q = memory[d].control() ^ int(flip)
        expected = t+(5685 if q else 5504)
        assert (start, value) == (expected, q), (start, value, expected, q)
    else:
        assert start is None
    return dict(backend=name, slots=len(word), address=d if d >= 0 else None,
                site=SITE, first=start, read_tick=None if start is None else start+12,
                result=value, last_tick=len(column)-1, intervention=action)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ops', nargs='*')
    parser.add_argument('--pairs', nargs='+', required=True,
                        help='two raw control bits per page, low address first')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', action='store_true',
                        help='diagnostic restoration of the selected write')
    args = parser.parse_args()
    print(replay(tuple(args.ops), tuple(args.pairs), args.backend, args.flip))


if __name__ == '__main__':
    main()
