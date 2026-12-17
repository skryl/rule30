"""An unbounded comparison using independent cubic Bobbin clocks."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import release
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import pack


class Result(NamedTuple):
    residues: int
    input_bits: int
    decision: int
    last: int
    survivors: int
    command_bound: int


def script(j, xs):
    """Each timer is encoded locally. The deadline never inspects the list."""
    return release(j, 4) + ''.join(release(i, 5) for i in xs)


def width_bound(j, xs):
    return 35*j**3+4 + sum(35*i**3+5 for i in xs)


def replay(j, xs):
    digits = script(j, xs)
    w = pack(digits)
    width = width_bound(j, xs)
    if len(w) != 30*len(digits)+21 or len(digits) > width:
        raise AssertionError('input size')
    decision = None
    for n, (t, u, s) in enumerate(literal(w, 2*j+4), -2):
        if 0 <= n <= 2*j:
            if s.write != 0 or 4 in s.ones or len(s.ones) > len(digits):
                raise AssertionError((n, 'unexpected pre-deadline state'))
        if n == 2*j:
            if s.ones[:4] != (3, 3, 3, 3):
                raise AssertionError('deadline did not arrive')
        if n == 2*j+1:
            if s.write != 4 or 3 in s.ones or not u:
                raise AssertionError('not at the terminal decision')
            decision = t
    if n != 2*j+2 or decision is None:
        raise AssertionError('early exhaustion')
    if (not u) != all(i <= j for i in xs):
        raise AssertionError('wrong verdict')
    if s.ones and (s.write != 4 or 3 in s.ones):
        raise AssertionError('the surviving family did not stay closed')
    if t > (75+10*j)*len(digits)+45:
        raise AssertionError('command bound')
    return Result(len(digits), len(w), decision, t, len(s.ones), (75+10*j)*width+45)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('deadline', type=int)
    parser.add_argument('timers', type=int, nargs='*')
    args = parser.parse_args()
    r = replay(args.deadline, args.timers)
    print(f'residues={r.residues} input bits={r.input_bits} decision={r.decision}')
    if r.survivors:
        print(f'at command {r.last}, {r.survivors} highs, permanent survival')
    else:
        print(f'first empty command={r.last}')
    print(f'command bound={r.command_bound}')


if __name__ == '__main__':
    main()
