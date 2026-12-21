"""A finite input stack drives an autonomous pair of live source counts.

The polynomial installation stores the initial bits in separate fields.
Only the five Bobbin appendants act on the binary queue thereafter.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, deposit
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send

PHASES = ('00444', '04440')
FIRST = ('31111333', '31100111002312442202233')
LAST = ('33110002220140331033', '33110002220140033103')
FRONT = ('31003340041100313', '31100334004110033')
REAR = ('31033140041033', '31033114004103')
IMAGE = ('222212', '1', '0', '221222', '222122')
INNER = '00010'
COLLAPSE = '042444444324441344104444444444444144441344444144444332444444330'
CHANGE = (('0', '01'), ('10', '1'))
ANSWERS = {
    '00000': '021',
    '00001': '234',
    '00010': '101',
    '00011': '0231',
    '00100': '2',
    '00101': '134',
    '00110': '22',
    '00111': '2133',
    '01000': '01',
    '01001': '0312',
    '01010': '11',
    '01011': '21133',
    '01100': '02',
    '01101': '22013',
    '01110': '0',
    '01111': '10311',
    '10000': '04',
    '10001': '433',
    '10010': '24',
    '10011': '023',
    '10100': '143',
    '10101': '0223',
    '10110': '0040',
    '10111': '3103',
    '11000': '213',
    '11001': '133',
    '11010': '1402',
    '11011': '103',
    '11100': '23',
    '11101': '22234',
    '11110': '0004',
    '11111': '',
}


def digits(w):
    return tuple(map(int, w))


def check(bits):
    if set(bits) - set('01'):
        raise ValueError('expected binary digits')
    return digits(bits)


def bank(v):
    return tuple(x+1 for x in check(v))


def update(v, w):
    """String substitution for the bank, independent of its binary replay."""
    check(v)
    for b in check(w):
        v = ''.join(CHANGE[b][int(x)] for x in v)
    return v


def counts(v, w):
    check(v)
    x, y = v.count('0'), v.count('1')
    for b in check(w):
        if b:
            y += x
        else:
            x += y
    return x, y


def stack(w, end=''):
    """Alternative exact tail substitution. Can grow exponentially."""
    for b in check(w)[::-1]:
        end = FRONT[b]+''.join(IMAGE[int(d)] for d in end)+REAR[b]
    return end


def slots(word):
    return ''.join('0'*i+'1'+'0'*(4-i) for i in word)


def pin(age, fields, b):
    active = deposit(age, digits(fields[b]))
    other = deposit(age, digits(fields[1-b]))
    return slots(active)+'0'*(5*len(other))


def install(v, w, end=()):
    """For a given width, every site depends on at most one input bit."""
    left = [slots(bank(v))]
    right = []
    for j, b in enumerate(check(w)):
        left.append(pin(5*j, FIRST, b))
        right.append(pin(5*j, LAST, b))
    return ''.join(left)+slots(deposit(5*len(w), end))+''.join(reversed(right))


@cache
def release(mask):
    """A 1 in position r requests exhaustion on total residue r."""
    if mask not in ANSWERS:
        raise ValueError('expected five binary digits')
    return convert(digits(COLLAPSE), digits(COLLAPSE[1:]+'0'), digits(ANSWERS[mask]))


def permanent(cursor, word):
    safe = {0: {0, 1, 2}, 1: {2}, 4: {0, 1, 2, 4}}
    return bool(word) and set(word) <= safe.get(cursor, set())


class Replay(NamedTuple):
    initial_bits: int
    input_steps: int
    registers: tuple[int, int]
    selected_phase: int
    sweeps: int
    commands: int
    exhausted: bool


def replay(v, w, mask):
    """Sweep a shared DAG of raw binary substrings, including all padding."""
    end = release(mask)
    bits = install(v, w, end)
    machine = Binary()
    node = machine.literal(bits)
    consumed = 0
    steps = 5*len(w)
    x, y = counts(v, w)
    phase = (x+y) % 5
    for t in range(steps+72):
        if t == steps:
            expected = State(0, bank(update(v, w))+end)
            if scan(consumed, machine.bits(node)) != expected:
                raise AssertionError('wrong bank or end program')
        if t == steps+64:
            expected = send(phase, digits(ANSWERS[mask]))
            if scan(consumed, machine.bits(node)) != expected:
                raise AssertionError('wrong handoff')
        if t == steps+71:
            cursor, high = scan(consumed, machine.bits(node))
            if mask[phase] == '1':
                if high:
                    raise AssertionError('surviving highs on the draining branch')
            elif not permanent(cursor, high):
                raise AssertionError('no survival certificate')
        length = machine.length[node]
        machine, node = machine.sweep(node, consumed % 5)
        consumed += length
    if bool(node) == (mask[phase] == '1'):
        raise AssertionError('exhaustion mismatch')
    return Replay(len(bits), len(w), (x, y), phase, steps+72, consumed, not node)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits', help='input bits, consumed from left to right')
    parser.add_argument('--bank', default='01')
    parser.add_argument('--mask', default='10000', help='which of the five totals should drain')
    args = parser.parse_args()
    print(replay(args.bank, args.bits, args.mask))
