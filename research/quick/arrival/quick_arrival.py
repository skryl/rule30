"""Replay thirty exact first-alarm slots with the same Rule 30 clock."""
from research import REPO_ROOT
from pathlib import Path
from research.quick.mixer.quick_mixer import left_cycle, roll

SITES = [19, 40, 72, 95, 122, 157, 170, 200, 226, 248, 278, 301, 332, 311, 375,
         421, 389, 418, 442, 507, 539, 566, 591, 611, 642, 667, 697, 811, 911]


def main():
    lean = (REPO_ROOT / 'Rule30' / 'QuickMixerDelay.lean').read_text()
    base = int(lean.split('def base := ')[1].splitlines()[0], 0)
    assert hex(sum(n << (10*i) for i, n in enumerate(SITES))) in lean
    assert len(set(SITES)) == 29
    last = 101+108*29
    end = last+108*8
    width = end+8
    west = 0
    for bit in left_cycle(['sample', 'emit'], width):
        west = 2*west + bit
    flips = []
    for k, j in enumerate(SITES+[None]):
        x = base if j is None else base ^ (1 << (j-1))
        assert x.bit_length() <= 922
        if j and x < base:
            flips.append(j)
        y = (x << width) | west
        pulses = []
        for t in range(end+1):
            if (y >> (width-t)) & 31 == 16:
                pulses.append(t)
            y = roll(y)
        assert pulses == list(range(101+108*k, end+1, 108))
    print('All 30 first reports from 101 through', last, 'and every tick through', end, 'passed.')
    print('One-to-zero flips', flips)


if __name__ == '__main__':
    main()
