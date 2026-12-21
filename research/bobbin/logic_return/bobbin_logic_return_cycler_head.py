"""A live source command writes a bank or an autonomous two-mode counter.

Each count is loaded once. The command consumed at every step is always
one of the same five appendants. Repeated binary words are shared to keep
the replay small. No checkpoint, summary or prediction drives a step.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

from .bobbin_logic_return_cycler_dispatch import (
    AFTER, BEFORE, CLEAR, FINAL, LEFT, OUT, REST, RIGHT, STILL, Dispatch,
)


class Summary(NamedTuple):
    """Count and longest contiguous run of label 1 among the highs."""

    count: int
    peak: int
    left: int
    right: int
    all: bool

    def join(self, other):
        return Summary(
            self.count + other.count,
            max(self.peak, other.peak, self.right+other.left),
            self.left + (other.left if self.all else 0),
            other.right + (self.right if other.all else 0),
            self.all and other.all,
        )


EMPTY = Summary(0, 0, 0, 0, True)
ACTIVE = Summary(1, 1, 1, 1, True)
OTHER = Summary(0, 0, 0, 0, False)


def report(raw, node, phase):
    """Evaluate the summary by concatenation in command order."""
    @cache
    def block(x, p):
        if x < 3:
            return EMPTY if x < 2 else ACTIVE if p == 1 else OTHER
        a, b = raw.nodes[x]
        return block(a, p).join(block(b, (p+raw.length[a]) % 5))

    answer = block(node, phase)
    block.cache_clear()
    return answer


class Program(Dispatch):
    def wire(self, k, n, lanes, tail):
        if min(k, n, *(m for m, _ in lanes)) < 0:
            raise ValueError('negative passes or register input')
        quiet = '0'*(6*k+6)
        act = OUT*k+FINAL
        initial = (self.text(LEFT), self.pool.copies(self.text('0'), n), self.text(RIGHT))
        parts = list(initial)
        signals = REST
        for m, labels in lanes:
            gap = self.pool.pair(*(self.emit(b, self.convert(
                signals[b], STILL, self.text(labels[b]))) for b in (0, 1)))
            parts.extend((
                self.convert(act, quiet, self.pool.pair(gap, self.text(BEFORE))),
                self.pool.copies(self.text('0'), m),
                self.convert(quiet, quiet, self.text(AFTER)),
            ))
            signals = (STILL, STILL)
            act = quiet
        end = self.pool.pair(*(self.emit(b, self.convert(
            signals[b], CLEAR[b]+'1', self.text(tail[b]))) for b in (0, 1)))
        parts.append(self.convert(act, '020300'*k+'020334', end))
        return self.literal(0, self.pool.join(*parts))

    def head(self, k, n, m):
        end = tuple(convert((1,), (q,), (2,)) for q in (0, 4))
        return self.wire(k, n, ((m, ((), ())),), end)

    def router(self, k, n, regs):
        lanes = []
        for x, y, z, side in regs:
            if len(side) != 2 or any(bit not in (0, 1) for bit in side):
                raise ValueError('two routing bits needed per lane')
            before = tuple(convert((1,), (0,), () if bit else (2,)) for bit in side)
            after = tuple(convert((0,), (1,), (2,) if bit else ()) for bit in side)
            lanes.extend(((x, (convert((1,), (1,), (2,)),)*2), (y, before), (z, after)))
        return self.wire(k, n, lanes, (convert((1,), (4,), (2,)),)*2)

    def bank(self, k, n, regs):
        previous = (0, 0)
        lanes = []
        for x, low, high in regs:
            if min(x, low, high) < 0:
                raise ValueError('negative register or rate')
            labels = tuple(convert((1,), (1,), (0,)*r+(2,)) for r in previous)
            lanes.append((x, labels))
            previous = (low, high)
        tail = tuple(convert((1,), (4,), (0,)*r+(2, d))
                     for r, d in zip(previous, (1, 4)))
        return self.wire(k, n, lanes, tail)


class Launch(NamedTuple):
    bits: int
    commands: int
    summary: Summary


def suffix(raw, node, keep):
    if not keep:
        return ''
    if raw.length[node] <= keep:
        return raw.bits(node)
    a, b = raw.nodes[node]
    d = raw.length[b]
    if d >= keep:
        return suffix(raw, b, keep)
    return suffix(raw, a, keep-d)+raw.bits(b)


class Watch:
    """Slide a fixed word over the actual command stream.

    The peak test separately excludes matches wholly before launch.
    Keep the final raw startup commands to check windows crossing launch.
    """

    def __init__(self, d):
        if d <= 0:
            raise ValueError('positive pattern size required')
        self.d = d
        self.word = '00100'*d+'1'
        self.tail = ''
        self.ends = []

    def prefix(self, raw, node):
        self.tail = (self.tail+suffix(raw, node, 5*self.d))[-5*self.d:]

    def feed(self, time, bits):
        text = self.tail+bits
        first = time-len(self.tail)
        for i in range((4-first) % 5, len(text)-5*self.d, 5):
            if text.startswith(self.word, i):
                self.ends.append(first+i+5*self.d)
        self.tail = text[-5*self.d:]


def start(k, seed, measure, watch=None):
    raw, node = seed
    size = raw.length[node]
    time = 0
    summary = EMPTY
    for _ in range(6*k+42):
        if watch is not None:
            watch.prefix(raw, node)
        if measure:
            summary = summary.join(report(raw, node, time % 5))
        width = raw.length[node]
        raw, node = raw.sweep(node, time % 5)
        time += width
    return Launch(size, time, summary), raw, node


def choice(k, n):
    if (k+n) % 5 not in (0, 2):
        raise ValueError('expected 0 or 2 modulo five after the first update')
    return (k+n) % 5 == 2


def threshold(k):
    minimal = (start(k, Program().head(k, (r-k) % 5, 0), True)[0]
               for r in (0, 2))
    return 1+max(x.summary.peak for x in minimal)


def head(k, n, m, rounds, watch=None):
    b = choice(k, n)
    info, raw, node = start(k, Program().head(k, n, m), True, watch)
    if watch is not None and watch.d <= info.summary.peak:
        raise ValueError('pattern shorter than the startup guarantee')
    time = info.commands
    step = 3 if b else 2
    for i in range(step*rounds+1):
        bits = raw.bits(node)
        if watch is not None:
            watch.feed(time, bits)
        if i % step == 0:
            p, digits = scan(time, bits)
            if p != 4*int(b) or digits != (1,)*(m+(i//3 if b else 0))+(2,):
                raise AssertionError('wrong held or incremented counter')
        if i and ('11' in bits) != (b and i % 3 == 0):
            raise AssertionError('wrong pair signal')
        raw, node = raw.sweep(node, time % 5)
        time += len(bits)
    if watch is not None and not b and watch.ends:
        raise AssertionError('false trigger on hold')
    return info


def values(digits):
    fields = []
    count = 0
    for d in digits:
        if d == 2:
            fields.append(count)
            count = 0
        elif d == 1:
            count += 1
    return tuple(x-fields[0] for x in fields[1:])


def bank(k, n, regs, rounds):
    b = choice(k, n)
    info, raw, node = start(k, Program().bank(k, n, regs), False)
    time = info.commands
    result = []
    for i in range(3*rounds+1):
        bits = raw.bits(node)
        if i % 3 == 0:
            p, digits = scan(time, bits)
            got = values(digits)
            want = tuple(a[0]+(i//3)*a[1+b] for a in regs)
            if p != 4 or got != want:
                raise AssertionError('wrong live register bank')
            result.append(got)
        if i and bits[-2] != str(int(b and i % 3 == 1)):
            raise AssertionError('wrong rear signal')
        raw, node = raw.sweep(node, time % 5)
        time += len(bits)
    return info.bits, info.commands, tuple(result)


def cells(digits):
    fields = []
    n = r = 0
    for d in digits:
        if d == 2:
            fields.append((n, r))
            n = r = 0
        elif d == 1:
            n += 1
        elif d == 0:
            r += 1
        else:
            raise AssertionError('unexpected register symbol')
    if not fields or n or r:
        raise AssertionError('unterminated register array')
    return tuple((x-fields[0][0], y) for x, y in fields[1:])


def router(k, n, regs, rounds):
    b = choice(k, n)
    info, raw, node = start(k, Program().router(k, n, regs), False)
    time = info.commands
    result = []
    for i in range(3*rounds+1):
        bits = raw.bits(node)
        if i % 3 == 0:
            p, digits = scan(time, bits)
            got = cells(digits)
            if result:
                want = tuple((x+y, y) for x, y in result[-1])
            else:
                want = tuple(pair for x, y, z, sel in regs
                             for pair in ((x, y*sel[b]), (z, y*(1-sel[b]))))
            if p != 4 or got != want:
                raise AssertionError('wrong routed addend')
            result.append(got)
        raw, node = raw.sweep(node, time % 5)
        time += len(bits)
    return info.bits, info.commands, tuple(result)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('k', type=int)
    p.add_argument('n', type=int)
    p.add_argument('m', type=int)
    p.add_argument('--rounds', type=int, default=20)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument('--bank', action='store_true')
    modes.add_argument('--router', action='store_true')
    args = p.parse_args()
    if min(args.k, args.n, args.m, args.rounds) < 0:
        p.error('nonnegative inputs only')
    if args.router:
        print(router(args.k, args.n, ((7, args.m, 1, (0, 1)),), args.rounds))
    elif args.bank:
        regs = ((args.m, 0, 3), (7, 2, 1), (4, 1, 0))
        print(bank(args.k, args.n, regs, args.rounds))
    else:
        detector = Watch(threshold(args.k))
        print(head(args.k, args.n, args.m, args.rounds, detector))
        print('word length', len(detector.word), 'ending commands', detector.ends)


if __name__ == '__main__':
    main()
