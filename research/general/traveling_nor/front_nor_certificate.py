#!/usr/bin/env python3
"""Reproduce the eleven finite-certificate modules for the NOR chain."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from research.general.traveling_nand.front import tick
from research.general.traveling_nand.front_certificate import Prefixes, Step, transitions
from research.general.traveling_nor.front_nor import carrier, not_word, or_word


@dataclass
class PathData:
    name: str
    classes: tuple
    word: int
    steps: list
    cut: int
    phase: int = 4

    def cut_at(self, i):
        return self.cut if i == len(self.steps) else self.steps[i].cut

    def label(self, i):
        if i == 0:
            return self.classes[0]
        return self.classes[1] if i == len(self.steps) else f'q{i}'


def growing(cycle, word, lag, end_shift, budget, invert):
    """Explore all extensions, then merge into the old traveling profile."""
    extra_width = 486 if invert else 0
    row = word
    cut = cycle[2].cut + lag + extra_width
    before = cycle[2].before
    joined = False
    steps = []
    for i in range(930 if invert else 540):
        pins = (row >> (cut-2)) & 3
        need = 100 if joined or (invert and i < 209) else budget
        n = 0
        while len(before.values) << n < need and before.width + n < 24:
            n += 1
        width = before.width + n
        vals = [tick(pins | (v << 2) | (h << (before.width+2))) & ((1 << width)-1)
                for h in range(1 << n) for v in before.values]
        diff = 0
        for v in vals:
            diff |= v ^ vals[0]
        gain = (diff & -diff).bit_length()-1 if diff else width
        low = vals[0] & ((1 << gain)-1)
        after = Prefixes(width-gain, sorted({v >> gain for v in vals}))
        new_cut = cut - 2 + gain
        ncycle, phase = divmod(i+3, 390)
        ref = cycle[phase]
        goal = ref.cut + extra_width - 486*ncycle + end_shift
        if (i > (600 if invert else 500) and new_cut == goal and
                after.width == ref.before.width and
                set(after.values) <= set(ref.before.values)):
            after = ref.before
            joined = True
        index = {v: j for j, v in enumerate(after.values)}
        assert len(index) < 256
        routing = [index[v >> gain] for v in vals]
        steps.append(Step(cut, before, n, gain, pins, low, routing))
        before, cut, row = after, new_cut, tick(row)
    return steps, cut, before


def paths():
    cycle = list(transitions())
    classes = {'entry': cycle[2].before, 'middle': cycle[152].before}
    words, parts = {}, []
    # Number of extensions requested at each active cut.
    plans = [('keepT', 0, 0, -19, 21), ('keepF', 0, 19, 0, 29),
             ('setT', 1, 0, -19, 28), ('setF', 1, 19, -19, 19)]
    for name, bit, lag, delta, count in plans:
        w = words[name] = or_word(bit, lag)
        data, cut, end = growing(cycle, w, lag, delta, count, False)
        assert end == classes['middle']
        parts.append(PathData(name, ('entry', 'middle'), w, data, cut))
    words['approach'] = carrier()
    w = words['coast'] = carrier(152)
    data = cycle[152:390] + [
        Step(s.cut-486, s.before, s.extra, s.gain, s.pins, s.common, s.targets)
        for s in cycle[:2]]
    parts.append(PathData('coast', ('middle', 'entry'), w, data, cycle[2].cut-486, 154))
    yield False, classes, words, parts

    groups, words, parts = {}, {}, []
    for suffix, lag, count in [('T', 0, 63), ('F', 19, 22)]:
        flip, drift, via = ('flip'+suffix, 'drift'+suffix, 'through'+suffix)
        w = words[flip] = not_word(lag)
        data, cut, end = growing(cycle, w, lag, -lag, count, True)
        groups[via] = data[390].before
        parts.append(PathData(flip, ('entry', via), w, data[:390], data[390].cut))
        for _ in range(390):
            w = tick(w)
        words[drift] = w
        dest = 'middle'
        if lag == 0:
            groups['wide'] = end
            dest = 'wide'
        parts.append(PathData(drift, (via, dest), w, data[390:], cut))
    yield True, groups, words, parts


def headers(invert, classes, words):
    text = ('''import Rule30.PulseCuts

/-!
A fixed strip inserted before the traveling signal. The same strip
makes the two incoming phases exchange their offsets.
-/
namespace Rule30.Rotor.Front.Pulse

''' if invert else '''import Rule30.FrontPass

/-!
The two cuts of the traveling signal and its six allowed transitions.
Bit zero in each reference word is the leftmost packed site.
-/
namespace Rule30.Rotor.Front.Pulse

''')
    if not invert:
        for name, group in classes.items():
            text += f'def {name} : Class := {group.lean()}\n\n'
    for name, word in words.items():
        if invert:
            group = ('through'+name[-1]) if name.startswith('flip') else 'wide'
            if name != 'driftF':
                text += f'def {group} : Class := {classes[group].lean()}\n\n'
        text += f'def {name}Word : Nat := 0x{word:x}\n\n'
    return text + 'end Rule30.Rotor.Front.Pulse\n'


def table(invert, part):
    count, name = len(part.steps), part.name
    label, cut, phase = part.label, part.cut_at, part.phase
    base = 'PulseFlipCuts' if invert else 'PulseCuts'
    lines = [f'''import Rule30.{base}

/-!
The {count}-tick {name} transition. Every step checks all allowed
continuations at the current cut, including each extension bit.
-/
namespace Rule30.Rotor.Front.Pulse.{name}Check
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000''']
    for k in range(30, count, 30):
        lines.append(f'private def q{k} : Class := {part.steps[k].before.lean()}')
    for i in range(0, count, 30):
        j = i + 30
        lines.append(f'\nprivate def packet{i} : List Point := [')
        for k in range(i, j):
            last = k+1 == j
            dst = label(j) if last else part.steps[k+1].before.lean()
            lines.append(f'  ⟨{part.steps[k].lean()},{dst}⟩' + (']' if last else ','))
        lines.append(f'\nprivate theorem go{i} : Route {label(i)} {label(j)} {phase+i} '
                     f'(evolve {name}Word {i}) {cut(i)} 30 {cut(j)} :=')
        lines.append(f'  checked packet{i} (by decide +kernel)')

    def join(i, j):
        if j-i == 30:
            return f'go{i}'
        m = 30*((i+j)//60)
        left, right = join(i, m), join(m, j)
        lines.append(f'\nprivate theorem path{i}_{j} : Route {label(i)} {label(j)} {phase+i} '
                     f'(evolve {name}Word {i}) {cut(i)} {j-i} {cut(j)} :=')
        lines.append(f'  @Route.combine {j-m} {m-i} {i} {cut(i)} {cut(m)} {name}Word {cut(j)} '
                     f'{phase+i} {label(i)} {label(m)} {label(j)} {left} {right}')
        return f'path{i}_{j}'

    proof = join(0, count)
    lines.append(f'\ntheorem {name} : Route {label(0)} {label(count)} {phase} '
                 f'{name}Word {cut(0)} {count} {cut(count)} :=')
    lines.append(f'  by simpa only [evolve] using {proof}\n\nend Rule30.Rotor.Front.Pulse.{name}Check')
    return '\n'.join(lines) + '\n'


def files():
    for invert, classes, words, parts in paths():
        yield ('PulseFlipCuts' if invert else 'PulseCuts'), headers(invert, classes, words)
        for part in parts:
            yield 'Pulse'+part.name[0].upper()+part.name[1:], table(invert, part)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write generated files to this directory')
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for module, content in files():
        if args.output:
            (args.output / f'{module}.lean').write_text(content)
        else:
            path = REPO_ROOT / 'Rule30' / f'{module}.lean'
            if path.read_text() != content:
                raise SystemExit(f'Certificate differs at {path}')
        print(module)


if __name__ == '__main__':
    main()
