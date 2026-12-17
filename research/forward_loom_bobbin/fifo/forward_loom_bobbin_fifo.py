"""Bobbin's exact FIFO of one positions and its X/Y input language.

These are source commands. No Rule 30 interpreter is assumed.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.general.rule30.rule30 import Program, binary

SOURCE = Program(TABLE)
PUT = ((0,), (2,), (1,), (), (2, 3))


class State(NamedTuple):
    write: int
    ones: tuple[int, ...]


def scan(t, tape):
    return State((t+len(tape)) % 5, tuple(
        (t+i) % 5 for i, b in enumerate(binary(tape)) if b == '1'))


def send(write, ones):
    result = []
    for r in ones:
        result.extend((write+i) % 5 for i in PUT[r])
        write = (write+(r == 3)) % 5
    return State(write, tuple(result))


def pop(state):
    if not state.ones:
        raise ValueError("no next one")
    head = send(state.write, state.ones[:1])
    return State(head.write, state.ones[1:]+head.ones)


def load(bits, zeros=1):
    if zeros < 0:
        raise ValueError("negative zero count")
    return ''.join((X, Y)[int(b)] for b in binary(bits)) + '0'*zeros


def count(bits):
    zeros = 0
    ones = []
    for b in binary(bits):
        if b == '0':
            zeros += 1
        else:
            ones.append((zeros+2) % 5)
    return State((zeros+1) % 5, tuple(ones))


def steer(write, ones):
    """At most four X records to position each write, then a Y."""
    if not 0 <= write < 5 or any(not 0 <= d < 5 for d in ones):
        raise ValueError("expected residues modulo five")
    p = 1
    parts = []
    for r in ones:
        parts.append('0'*((r-1-p) % 5)+'1')
        p = (r-1) % 5
    return ''.join(parts)+'0'*((write-p) % 5)


def code(tape):
    return '000'+''.join(('0', '10')[int(b)] for b in binary(tape))+'0'


def lag(tape):
    return 45+10*len(tape)+15*tape.count('1')


def raw(tape, commands):
    """All command times including a constant empty tail after exhaustion."""
    out = [w for _, w in SOURCE.states(tape, commands)]
    return out + ['']*(commands+1-len(out))


def generations(tape, n):
    """Literal tapes and states at generation boundaries, from source rules."""
    t = 0
    for k in range(n+1):
        yield t, tape, scan(t, tape)
        if k < n:
            end = t + len(tape)
            for _, tape in SOURCE.states(tape, len(tape), t % 5):
                pass
            t = end


def dates(n):
    """First n phase-two high dates on Y0000."""
    return [2 if k == 0 else 7+15*k*(k+1)//2 for k in range(n)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='?', default='1001011')
    parser.add_argument('--commands', type=int, default=100)
    args = parser.parse_args()
    u = binary(args.bits)
    for t, w, state in generations(load(u), 2):
        print(f't={t} tape={w} {state}')
    if count(u) != state:
        raise AssertionError("prefix count")
    setting = code(u)
    print('raw tape', u, 'as X/Y bits', setting, 'lag', lag(u))
    through = max(args.commands, len(u))
    original = raw(u, through)
    other = raw(load(setting), through+lag(u))
    if any(not w for w in other[:lag(u)]) or original[len(u):] != other[lag(u)+len(u):]:
        raise AssertionError("command comparison")
    print('full tape agreement from original command', len(u), 'through', through)
    print('Y0000 high phase-two dates', dates(10))


if __name__ == '__main__':
    main()
