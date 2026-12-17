#!/usr/bin/env python3
"""Regenerate FrontTable.lean on stdout, or the packed FrontProfile positions."""

from argparse import ArgumentParser
from dataclasses import dataclass
from research.general.traveling_nand.front import stock, tick, rotate, DRIVE, MASK


def pack(width, values):
    return sum(v << (i*width) for i, v in enumerate(values))


@dataclass
class Prefixes:
    width: int
    values: list

    def lean(self):
        return f'⟨{self.width},{len(self.values)},0x{pack(24, self.values):x}⟩'


@dataclass
class Step:
    cut: int
    before: Prefixes
    extra: int
    gain: int
    pins: int
    common: int
    targets: list

    def lean(self):
        return f'⟨{self.extra},{self.gain},{self.pins},{self.common},0x{pack(8, self.targets):x}⟩'


def transitions():
    # Rightmost guaranteed site is initially +109. Grow the possible
    # prefix set to at least 100 extensions before each step.
    depth = -109
    width = 4750
    row = stock(width)
    current = Prefixes(0, [0])
    for t in range(2341):
        pins = (row >> (width-depth-1)) & 3
        extra = 0
        while len(current.values) << extra < 100:
            extra += 1
        span = current.width + extra
        bits = (1 << span)-1
        possible = [tick((q << (current.width+2)) | (v << 2) | pins) & bits
                    for q in range(1 << extra) for v in current.values]
        diff = 0
        for v in possible:
            diff |= v ^ possible[0]
        gain = (diff & -diff).bit_length()-1 if diff else span
        common = possible[0] & ((1 << gain)-1)
        nxt = Prefixes(span-gain, sorted({v >> gain for v in possible}))
        where = {v: i for i, v in enumerate(nxt.values)}
        targets = [where[v >> gain] for v in possible]
        if t >= 1950:
            assert span <= 24 and len(nxt.values) < 256
            yield Step(width+1-depth, current, extra, gain, pins, common, targets)
        current = nxt
        depth += 2-gain
        row = tick(row)


def profile():
    w = stock(4750)
    ring = DRIVE
    positions = []
    for t in range(2340):
        if t >= 1950:
            diff = w ^ (ring * ((1 << 4750)-1) // MASK)
            positions.append(4751-(diff & -diff).bit_length()-2400)
        w, ring = tick(w), rotate(ring)
    return hex(pack(10, positions))


def generate():
    steps = list(transitions())
    assert steps[0].before == steps[-1].before
    assert steps[0].cut == steps[-1].cut+486
    assert sum(len(s.targets) for s in steps[:-1]) == 57967

    def name(i):
        return 'init' if i in (0,390) else f'c{i}'

    print('''import Rule30.FrontPass

/-!
Certificate for a moving cut on the 19-cell periodic background.
Each row of the table supplies the possible short right prefixes,
all the transitions, and the next named class. Every inclusion is
rechecked by the kernel using the physical Rule 30 update.
-/
namespace Rule30.Rotor.Front

set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
''')
    print(f'def stock : Nat := 0x{stock(4750):x}\n')
    print(f'def init : Class := {steps[0].before.lean()}\n')
    for k in range(30,390,30):
        print(f'private def c{k} : Class := {steps[k].before.lean()}')
    for k in range(0,390,30):
        end = k+30
        print(f'\nprivate def list{k} : List Point := [')
        for i in range(k,end):
            dst = name(end) if i+1 == end else steps[i+1].before.lean()
            print(f'  ⟨{steps[i].lean()},{dst}⟩' + (',' if i+1 < end else ']\n'))
        print(f'private theorem sweep{k} : Route {name(k)} {name(end)} {k} (evolve stock {1950+k}) {steps[k].cut} 30 {steps[end].cut} :=')
        print(f'  checked list{k} (by decide +kernel)')
    term = 'sweep0'
    for i in range(30,390,30):
        term = f'({term}.combine sweep{i})'
    print('\ntheorem cycle : Route init init 0 (evolve stock 1950) 2333 390 1847 :=')
    print(f'  {term}\n\nend Rule30.Rotor.Front')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--profile', action='store_true')
    if parser.parse_args().profile:
        print(profile())
    else:
        generate()
