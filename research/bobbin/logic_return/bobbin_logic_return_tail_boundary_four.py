"""Four-state and signed-weight rear ports for the augmented five-rule queue.

Four-state playback can translate a supplied head stream into actual Rule 30
meter records. The head stream and the rear gate remain external in that
test. The command-level models take only a positive initial multiplicity.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SOURCE
from research.bobbin.logic_return.bobbin_logic_return_tail_boundary import (
    DELTA, PACKET, Report,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_dfa import (
    prepare, probes,
)

# Stored one above the signed weights, in low/high pairs by phase.
WEIGHTS = ('1112120211', None, '0112111112', '0212121211', '1112111202',
           '1112111202', '0212111210', '0212121211', '1102121211')
CAPACITY = (3, 5, 3, 2, 3, 2, 3, 2, 3)
LIMIT = (4, 7, 4, 3, 5, 4, 5, 3, 3)
RETURN = '00001000010000010000010001000010000'


class Command(NamedTuple):
    phase: int
    stage: int
    bit: int
    armed: bool
    report: bool


def weighted(n):
    """Use the meter's pair as parity in stage one. There is no delay line."""
    if n < 1:
        raise ValueError('expected a positive number of units')
    q = deque((RETURN[-2:] + RETURN[:-2])*n+'0'*14)
    k = CAPACITY[0]
    t = pc = odd = insertions = 0
    while q:
        b = int(q.popleft())
        p = t % 5
        if pc == 1:
            k += 2 if b else -odd
            odd ^= 1
        else:
            k += int(WEIGHTS[pc][2*p+b])-1
        if not 0 <= k <= LIMIT[pc]:
            raise AssertionError('balance outside the proved interval')
        if b:
            q.extend(SOURCE.rules[p])
        if k == 0:
            if odd or b:
                raise AssertionError('depletion outside the closing low')
            if pc == 1 and (p+1) % 5 != 4:
                return Report(t, (p+1) % 5, insertions+1)
            q.extend('0'*(10+DELTA[pc]))
            pc = (pc+1) % 9
            k = CAPACITY[pc]
            insertions += 1
        t += 1
    raise AssertionError('unexpected exhaustion before the report')


def table(phase, bit):
    if bit:
        return (1,)*4 if phase == 4 else (3,)*4
    return (0, 2, 0, 1) if phase == 4 else (0, 1, 2, 3)


def commands(n):
    """Advance one command at a time. No group widths or factors are read."""
    if n < 1:
        raise ValueError('expected a positive number of units')
    q = deque(PACKET*n+'00')
    pc, mode, p = 8, 0, 0
    while q:
        b = int(q.popleft())
        alarm = bool(b and mode == 0 and pc == 1 and p != 1)
        yield Command(p, pc, b, mode == 0, alarm)
        if alarm:
            return
        if b:
            if mode == 0:
                q.extend('0'*(15+DELTA[pc]))
                pc = (pc+1) % 9
            q.extend(SOURCE.rules[p])
        mode = table(p, b)[mode]
        p = (p+1) % 5
    raise AssertionError('unexpected exhaustion before the report')


def run(n):
    insertions = 0
    for t, c in enumerate(commands(n)):
        if c.report:
            return Report(t, c.phase, insertions)
        insertions += c.bit and c.armed
    raise AssertionError('missing report')


def trace(bits, *, backend='auto'):
    """Only source phase and current bit determine each supplied table."""
    if set(bits)-{'0', '1'}:
        raise ValueError('expected a binary head stream')
    script = [table(j % 5, int(bit)) for j, bit in enumerate(bits)]
    row = prepare(script)
    engine, levels = probes(row, len(script), backend=backend)
    return engine, levels


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('units', type=int)
    parser.add_argument('--orbit', action='store_true',
                        help='compile the head bits externally and replay meter entries')
    args = parser.parse_args()
    print('Signed weights', weighted(args.units))
    print('Four states', run(args.units))
    if args.orbit:
        records = list(commands(args.units))
        engine, levels = trace(''.join(str(c.bit) for c in records))
        if any(c.armed != (z == '1') for c, z in zip(records, levels)):
            raise AssertionError('raw entry probe disagreed with the four-state table')
        print(f'{len(records)} raw meter entries verified via {engine}')
        print('High commands with the raw zero flag',
              [j for j, c in enumerate(records) if c.bit and levels[j] == '1'])


if __name__ == '__main__':
    main()
