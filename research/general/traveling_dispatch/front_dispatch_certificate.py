#!/usr/bin/env python3
"""Independently replay the compact Lean search hints for the addressed pair."""

from research import REPO_ROOT
import re
from pathlib import Path

from research.general.traveling_nand.front import tick
from research.general.traveling_nand.front_certificate import pack, Prefixes, transitions
from research.general.traveling_dispatch.front_dispatch import BLOCK, START, TICKS, card, boundary, run
from research.general.traveling_pair.front_pair_certificate import cut, head, phase, lag

ROOT = REPO_ROOT


def signal(cycle, phase_index, i):
    point = cycle[phase_index+195*phase(i)]
    k = point.cut+START-4750+243*phase(i)+lag(i)
    return k, point.before


def fields(group):
    return group.width, len(group.values), pack(group.width, group.values)


def columns(second):
    a, b, _ = boundary(second)
    return pack(2, [((a >> k) & 1)+2*((b >> k) & 1) for k in range(TICKS)])


def check_data(cycle):
    spec = (ROOT/'Rule30/DispatchSpec.lean').read_text()
    browser = (ROOT/'docs/front_dispatch.mjs').read_text()
    for second, name in enumerate(('load', 'choose')):
        for bit in (0, 1):
            value = card(bool(second), bit) & ((1 << BLOCK)-1)
            assert f'def {name}{bit} : Nat := 0x{value:x}\n' in spec
            assert f'const {name}{bit}=0x{value:x}n;' in browser
        assert f'def {name}Edges : Nat := 0x{columns(second):x}\n' in spec
    for t, name in [(62, 'before'), (63, 'after')]:
        for state in range(2):
            _, s = signal(cycle, t, state)
            w, n, d = fields(s)
            assert f'def {name}{state} : Family := ⟨{w},{n},0x{d:x}⟩\n' in spec


def expected(cycle, name):
    second = not name.startswith('Leg') or int(name[3:]) >= 4
    if name.startswith('Leg'):
        digit = int(name[3:])
        if second:
            i, b, g = digit//4-1, digit//2 % 2, digit % 2
            start, length, val = 61, 1109, g
            target = 1-g if i == 1 else b
        else:
            i, val = digit % 2, digit//2
            start, length, target = 0, 1170, 1 if i else 2*val
        end = cut(target), cycle[2+195*phase(target)].before
    else:
        i, val = map(int, name[-2:])
        start, length = (0, 60) if name.startswith('Before') else (60, 1)
        end = signal(cycle, 2+start+length, i)
        target = None
    word = (head(i) << BLOCK) | (card(second, val) & ((1 << BLOCK)-1))
    word = run(word, start)
    if start == 61:
        word = (word & ~(3 << 1402)) | ((2*b+g) << 1402)
    source = signal(cycle, 2+start, i)
    return word, columns(second) >> (2*start), source, length, end, target


def audit(cycle, name, args):
    row, v, sw, sc, sd, k, duration, _, join, dw, dc, data, cap, hints = args
    w, cols, (pos, group), length, end, target = expected(cycle, name)
    assert (row, v, k, duration) == (w, cols, pos, length)
    assert (sw, sc, sd) == fields(group)
    if join:
        ref = cycle[(2+TICKS-length+join+195*phase(target)) % 390].before
        assert (dw, dc, data) == fields(ref)
    for i in range(duration):
        assert row & 3 == v & 3
        bound = (hints >> (10*(i//45))) & 1023 if i < join else 100
        width = group.width
        while width < (cap if i < join else 24) and len(group.values) << (width-group.width) < bound:
            width += 1
        pin = (row >> (k-2)) & 3
        mask = (1 << width)-1
        choices = [tick(pin | (a << 2) | (h << (group.width+2))) & mask
                   for h in range(1 << (width-group.width)) for a in group.values]
        delta = 0
        for a in choices:
            delta |= a ^ choices[0]
        gain = (delta & -delta).bit_length()-1 if delta else width
        row = tick(row)
        assert (row >> (k-2)) & ((1 << gain)-1) == choices[0] & ((1 << gain)-1)
        k += gain-2
        v >>= 2
        group = Prefixes(width-gain, sorted({a >> gain for a in choices}))
        if i+1 == join:
            assert group.width >= ref.width
            assert {a & ((1 << ref.width)-1) for a in group.values} <= set(ref.values)
            group = ref
        assert len(group.values) <= 1024
    assert (k, group) == end
    if target is not None:
        assert (row ^ head(target)) & ((1 << k)-1) == 0


def main():
    cycle = list(transitions())
    check_data(cycle)
    seen = set()
    for module in ('Contact', 'Load', 'Zero', 'One', 'Other'):
        src = (ROOT/f'Rule30/Dispatch{module}.lean').read_text()
        for name, nums in re.findall(r'namespace (\w+)\n\ndispatchCutCertificate pass ([^\n]+\n[^\n]+\n[^\n]+\n[^\n]+)', src):
            assert name not in seen
            seen.add(name)
            audit(cycle, name, list(map(lambda n: int(n, 0), nums.split())))
    assert seen == ({f'Leg{i}' for i in range(16)} |
                    {f'{m}{i}{g}' for m in ('Before', 'Write') for i in range(3) for g in range(2)})
    print('The 28 paths, four cards, two timelines and all controlled outputs passed')


if __name__ == '__main__':
    main()
