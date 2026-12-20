"""A conditional low-insertion port for the five-rule FIFO.

The queue replay consumes single commands. The optional Rule 30 replay
installs only the meter records for a *supplied* input string. It does
not connect the raw probe to the FIFO rear.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SLOTS, SOURCE
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_meter import clock, install

DELTA = (0, 2, 0, 4, 0, 1, 0, 1, 2)
UNIT = (1, 1, 2, 3, 2, 2)
PACKET = ''.join(SLOTS[d] for d in UNIT)


class Report(NamedTuple):
    command: int
    phase: int
    insertions: int


def seed(n):
    if n < 1:
        raise ValueError('expected a positive number of units')
    return PACKET*n + '0'*14


def signed(count, old, bit):
    updated = count+bit-old
    return updated, bool(old and updated == 0)


def run(n, *, rolling=False):
    """Only the first queue construction sees n. No sweep lengths are used."""
    q = deque(seed(n))
    past = deque([0]*10)
    age, count = 10, 0
    t = pc = insertions = 0
    while q:
        b = int(q.popleft())
        p = t % 5
        if rolling:
            saturated = count == 0
            old = past.popleft()
            past.append(b)
            count, edge = signed(count, old, b)
        else:
            saturated = age == 10
            edge = not b and age == 9
            age = 0 if b else min(age+1, 10)
        if b:
            if saturated and pc == 2 and p != 1:
                return Report(t, p, insertions)
            q.extend(SOURCE.rules[p])
        elif edge:
            q.extend('0'*(10+DELTA[pc]))
            pc = (pc+1) % 9
            insertions += 1
        t += 1
    raise AssertionError('unexpected exhaustion before the alarm')


def trace(bits, *, backend='auto'):
    """Build three signed meter keys from current and ten-step delayed bits.

    Returns raw zero probes and the positions of their delayed-bit gates.
    The delay and gating are supplied externally for this orbit check.
    """
    if set(bits)-{'0', '1'}:
        raise ValueError('nonbinary head stream')
    old = ('0'*10+bits)[:len(bits)]
    ops = ['R'+str(1+int(b)-int(a))*4 for a, b in zip(old, bits)]
    engine, probes = clock(install(ops), len(ops), backend=backend)
    gates = tuple(i for i, a in enumerate(old) if a == probes[i+1] == '1')
    return engine, probes, gates


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('units', type=int)
    parser.add_argument('--meter', action='store_true',
                        help='also simulate Rule 30 keys for the initial word only')
    args = parser.parse_args()
    direct = run(args.units)
    if direct != run(args.units, rolling=True):
        raise AssertionError('latch mismatch')
    print('Augmented FIFO', direct)
    if args.meter:
        engine, probes, gates = trace(seed(args.units))
        print(f'Initial word, supplied Rule 30 records ({engine})')
        print('Zero probes', probes)
        print('Gated commands', gates)


if __name__ == '__main__':
    main()
