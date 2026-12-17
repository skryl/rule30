#!/usr/bin/env python3
"""Reconstruct and compare the nine generated two-register Lean modules."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path

from research.general.traveling_nand.front import tick
from research.general.traveling_nand.front_certificate import Prefixes, pack, transitions
from research.general.traveling_nor.front_nor import carrier
from research.general.traveling_pair.front_pair import WIDTH, TIME, strip, header


@dataclass
class Step:
    cut: int
    before: Prefixes
    extra: int
    gain: int
    pins: int
    fixed: int
    targets: list

    def lean(self, dst):
        assert max(self.targets) < 1024
        return (f'⟨{self.extra},{self.gain},{self.pins},{self.fixed},'
                f'0x{pack(10, self.targets):x},{dst}⟩')


def family(s):
    return f'⟨{s.width},{len(s.values)},0x{pack(s.width, s.values):x}⟩'


def phase(i):
    return i % 2


def lag(i):
    return 19 * (i // 2)


def cut(i):
    return 38 + 8*phase(i) + lag(i)


def head(i):
    return carrier(2 + 195*phase(i), lag=243*phase(i)+lag(i)) >> (4750-2457)


def label(i):
    return str((head(i) >> 1) & 1) + str((head(i) >> 35) & 1)


def move(op, i):
    return i ^ 1 if op == 'T' else [1, 2, 0, 0][i]


def word(op, i):
    d = WIDTH[op]
    return (strip(op) & ((1 << d)-1)) | (head(i) << d)


def columns(op):
    w, v = word(op, 0), 0
    for t in range(TIME[op]):
        v |= (w & 3) << (2*t)
        w = tick(w)
    return v


def path(cycle, op, i):
    """Extend by free bits and project onto the reference family after contact."""
    k = WIDTH[op] + cut(i)
    target = move(op, i)
    offset = phase(target) ^ int(op == 'T')
    row, trace = word(op, i), columns(op)
    before = cycle[2 + 195*phase(i)].before
    joined = False
    bound, cap = ([(64, 24), (320, 36), (45, 36), (100, 48)][i]
                  if op == 'N' else (100, 24))
    for t in range(TIME[op]):
        assert (row & 3) == (trace >> (2*t)) & 3
        laps, h = divmod(t + 3 + 195*offset, 390)
        want = cycle[h].cut + WIDTH[op] + 2457 - 4750 - 486*laps
        want += 243*offset + lag(target) - (19 if op == 'N' else 0)
        ref = cycle[h].before

        pins = (row >> (k-2)) & 3
        threshold = 100 if t < 25 or joined else bound
        extra = 0
        while len(before.values) << extra < threshold and before.width + extra < cap:
            extra += 1
        width = before.width + extra
        choices = [tick(pins | (v << 2) | (hi << (before.width+2))) & ((1 << width)-1)
                   for hi in range(1 << extra) for v in before.values]
        diff = 0
        for v in choices:
            diff |= v ^ choices[0]
        gain = (diff & -diff).bit_length()-1 if diff else width
        fixed = choices[0] & ((1 << gain)-1)
        after = Prefixes(width-gain, sorted({v >> gain for v in choices}))
        next_cut = k + gain - 2
        if ((t > 100 or op == 'T') and next_cut == want and
                after.width >= ref.width and
                {v & ((1 << ref.width)-1) for v in after.values} <= set(ref.values)):
            after = ref
            joined = True
        index = {v: j for j, v in enumerate(after.values)}
        targets = [index[(v >> gain) & ((1 << after.width)-1)] for v in choices]
        yield Step(k, before, extra, gain, pins, fixed, targets)
        before, k, row = after, next_cut, tick(row)
        assert (row >> k) & ((1 << after.width)-1) in after.values
    assert k == cut(target) and before == cycle[2+195*phase(target)].before
    assert (row ^ head(target)) & ((1 << k)-1) == 0


def table(cycle, op, i):
    steps = list(path(cycle, op, i))
    n = len(steps)
    tag = label(i)
    name = op + tag
    suffix = 'half' if op == 'T' else 'shared'
    initial = ('u' if op == 'T' else 'w') + tag
    block = 15 if op == 'T' else (10 if i == 1 else 20)
    desc = 'NAND ' if op == 'N' else ''
    lines = [f'''import Rule30.PairCuts
set_option Elab.async false

/-!
The {desc}transition for X and Y starting as {tag}. Every row
at the unspecified continuation is allowed.
-/
namespace Rule30.Rotor.Front.Pair.{name}
set_option maxRecDepth 18000
set_option maxHeartbeats 45000000
''']

    def target(k):
        if k == 0:
            return 'ab'[phase(i)]
        if k == n:
            return 'ab'[phase(move(op, i))]
        return f'q{k}'

    def position(k):
        return steps[k].cut if k < n else cut(move(op, i))

    def route(a, b):
        return (f'Route {target(a)} {target(b)} {position(a)} {position(b)} '
                f'(evolve {initial} {a}) ({suffix} >>> {2*a}) {b-a}')

    for k in range(block, n, block):
        lines.append(f'private def q{k} : Family := {family(steps[k].before)}')
    for a in range(0, n, block):
        b = a + block
        lines.append(f'\nprivate def trace{a} : List Trial := [')
        for k in range(a, b):
            last = k+1 == b
            dst = target(b) if last else family(steps[k+1].before)
            lines.append('  ' + steps[k].lean(dst) + (']' if last else ','))
        lines.append(f'\nprivate theorem go{a} : {route(a,b)} :=\n'
                     f'  verified trace{a} (by decide +kernel)')

    def join(a, b):
        if a+block == b:
            return f'go{a}'
        k = block*((a+b)//(2*block))
        lhs, rhs = join(a, k), join(k, b)
        lines.append(f'\nprivate theorem run{a}_{b} : {route(a,b)} :=\n'
                     f'  @Route.combine {target(a)} {target(k)} {target(b)} {initial} {suffix} '
                     f'{position(a)} {position(k)} {position(b)} {k-a} {b-k} {a} {lhs} {rhs}')
        return f'run{a}_{b}'

    term = join(0, n)
    lines.append(f'\ntheorem pass : Route {target(0)} {target(n)} {position(0)} {position(n)} '
                 f'{initial} {suffix} {n} :=\n'
                 f'  by simpa only [evolve,Nat.shiftRight_zero] using {term}\n\n'
                 f'end Rule30.Rotor.Front.Pair.{name}')
    return '\n'.join(lines) + '\n'


def files():
    cycle = list(transitions())
    lines = ['''import Rule30.PairCheck

/-!
The two phases of the leading signal and their 19-site translates.
The names wXY give the two literal register bits at entry.
-/
namespace Rule30.Rotor.Front.Pair
''']
    lines.append(f'def a : Family := {family(cycle[2].before)}')
    lines.append(f'def b : Family := {family(cycle[197].before)}')
    for op, name, prefix in [('N', 'shared', 'w'), ('T', 'half', 'u')]:
        lines.append(f'def {name} : Nat := 0x{columns(op):x}')
        for i in range(4):
            lines.append(f'def {prefix}{label(i)} : Nat := 0x{word(op,i):x}')
    lines.append('\nend Rule30.Rotor.Front.Pair')
    yield 'PairCuts', '\n'.join(lines) + '\n'
    for op in 'TN':
        for i in range(4):
            yield 'Pair' + op + label(i), table(cycle, op, i)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write generated modules to a separate directory')
    args = parser.parse_args()
    root = REPO_ROOT / 'Rule30'
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for module, text in files():
        name = f'{module}.lean'
        if args.output:
            (args.output / name).write_text(text)
        elif (root / name).read_text() != text:
            raise SystemExit(f'Certificate differs at {name}')
        print(module)
    if f'def pad : Nat := 0x{header(0,0):x}\n' not in (root / 'PairStart.lean').read_text():
        raise SystemExit('Launch pad differs')


if __name__ == '__main__':
    main()
