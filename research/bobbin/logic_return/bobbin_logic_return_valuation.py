"""Read the first nonzero base-five digit of an exponent on the three-way source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import DIGITS, ENTER, UNIT
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import Machine, replay, suffixes

SCALE, STRIP = 0, 1
SIX, DROP, STALL = Op(1, 1, 0, 3), Op(0, 0, 0, 3), Op(0, 0, 1, 1)

# Low digits 3, 1, 4. STALL is outside the promised scaling histories.
PROGRAM = (
    ((SIX, SCALE), (STALL, SCALE), (DROP, STRIP)),
    ((DROP, STRIP), (None, False), (None, True)),
)


class Step(NamedTuple):
    phase: str
    count: int
    low: int


class Run(NamedTuple):
    stop: bool
    steps: tuple


def inspect_exponent(k):
    """Independent reference classification for the promise."""
    if k < 1:
        raise ValueError('positive exponent required')
    t = 0
    while k % 5 == 0:
        k //= 5
        t += 1
    if k % 5 not in (1, 3):
        raise ValueError('first nonzero low digit must be 1 or 3')
    return t, k % 5 == 1


def simulate(k):
    """Execute just the finite control and the population arithmetic."""
    if k < 1:
        raise ValueError('positive exponent required')
    n, phase = 5**k+3, SCALE
    steps = []
    while True:
        x, digit = divmod(n, 5)
        if digit not in DIGITS:
            raise ValueError('input left the three available residues')
        steps.append(Step(('scale', 'strip')[phase], n, digit))
        op, target = PROGRAM[phase][DIGITS.index(digit)]
        if op is None:
            return Run(target, tuple(steps))
        n, phase = op.evaluate(x), target


def check_step(step):
    """Replay one call on the binary source with the depth-one fallback marker."""
    state = ('scale', 'strip').index(step.phase)
    n, digit = divmod(step.count, 5)
    if n < 0 or digit != step.low:
        raise ValueError('invalid step')
    machine = Machine()
    control = machine.compile(PROGRAM, 1, state)
    raw, node = machine.install_node(machine.pool.pair(machine.units(step.count), control))
    paths = suffixes([op for op, _ in PROGRAM[state]])
    sweeps = len(ENTER[0])+len(paths[0])
    _, t, _, raw, node = execute(raw, node, sweeps)
    op, target = PROGRAM[state][DIGITS.index(digit)]
    if op is None:
        expected = () if target else (('0', 1),)
    else:
        expected = ((UNIT, op.evaluate(n)), ('0', 1))
    if not matches(raw, node, t, expected, cursor=0):
        raise AssertionError('one-call binary replay disagrees with the affine result')
    return sweeps


def binary(k, depth):
    """Replay the full unrolled source. Its memory cost grows rapidly with depth."""
    if k < 1 or depth < k+2:
        raise ValueError('positive exponent and enough calls required')
    return replay(5**k+3, depth, PROGRAM, SCALE)


def collision(m, p):
    """Opposite promised answers after m at distances divisible by p."""
    if m < 0 or p <= 0:
        raise ValueError('nonnegative transient and positive period required')
    scale = 1
    while p % 5 == 0:
        m, p, scale = m//5, p//5, 5*scale
    first = 5*m+1
    return scale*first, scale*(first+p*(2*pow(p, -1, 5) % 5))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--exponent', type=int, default=5)
    parser.add_argument('--check-calls', action='store_true',
                        help='also check each call independently on the binary source')
    parser.add_argument('--binary-depth', type=int,
                        help='replay the complete binary tape (depth 3 uses about 450 MB)')
    args = parser.parse_args()
    run = simulate(args.exponent)
    for i, step in enumerate(run.steps):
        print(f'{i:3d}  {step.phase:5s}  N={step.count}  low={step.low}')
    print('halt' if run.stop else 'stay live')
    if args.check_calls:
        total = sum(map(check_step, run.steps))
        print(f'Checked {len(run.steps)} separate binary calls over {total} total sweeps')
    if args.binary_depth is not None:
        print(binary(args.exponent, args.binary_depth))


if __name__ == '__main__':
    main()
