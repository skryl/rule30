"""A seven-sweep live return on the five-rule source and a terminal signal."""
from argparse import ArgumentParser

from .bobbin_logic_return import SLOTS, sweep
from .bobbin_logic_return_cycler_twin_duo import Frame, Move, passes
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

LEFT = '23342342133413434242014'
RIGHT = '01312101'
LOOP = '013121010342403412123342342133413434242014'
UNIT = LOOP*25
PULSE = '333'
PATTERN = '100011'

# Move right preserving the current symbol, then return left on blank.
# A one on the right is terminal.
TABLE = {(0, 0): Move(1, 0, False), (0, 1): Move(1, 1, False), (1, 0): Move(0, 0, True)}
LAYOUT = {(0, b): Frame(LEFT[1:], UNIT*5, UNIT*b, PULSE, RIGHT) for b in range(2)}
LAYOUT[1, 0] = Frame(LEFT[1:], UNIT, '', '', RIGHT)
LOADER = Frame(LEFT[1:], UNIT, "", PULSE, RIGHT)


def frame(n, m):
    if min(n, m) < 0:
        raise ValueError('expected nonnegative populations')
    return LEFT+UNIT*n+PULSE*m+RIGHT


def install(n, m):
    return ''.join(SLOTS[int(d)] for d in frame(n, m))+'0000'


def record(n, m, sweeps):
    """Emit literal FIFO rows. The only feedback is the five binary appendants."""
    t, w = 0, install(n, m)
    for _ in range(sweeps):
        yield t, w
        t, w = sweep(t, w)


def check(n, y, cycles):
    if cycles < 1:
        raise ValueError('expected a positive cycle count')
    low = list(record(n, 5*y, 7*cycles+2))
    high = list(record(n, 5*y+1, 9))
    for j in range(1, cycles+1):
        if scan(*low[7*j]) != (4, tuple(map(int, frame(n, 0)))):
            raise AssertionError('lost the bank')
    quiet = ''.join(w for _, w in low)
    loud = ''.join(w for _, w in high)
    t = high[6][0]+9
    if PATTERN in quiet or not loud.startswith(PATTERN, t):
        raise AssertionError('unexpected command-head stream')
    if any(low[7*j+1][1][2] != '0' for j in range(cycles+1)) or high[8][1][2] != '1':
        raise AssertionError('unexpected sample')
    return len(quiet), t


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--n', type=int, default=1)
    parser.add_argument('--y', type=int, default=2)
    parser.add_argument('--cycles', type=int, default=4)
    args = parser.parse_args()
    if not passes(TABLE, LAYOUT, 5, 7):
        raise AssertionError('failed a table branch')
    print('Three live rows, four neighbor pairs each, all passed.')
    length, t = check(args.n, args.y, args.cycles)
    print(f'Low branch retained {args.n} units for {args.cycles} periods. '
          f'No {PATTERN} in {length} commands.')
    print(f'High branch contains {PATTERN} at command {t}.')


if __name__ == '__main__':
    main()
