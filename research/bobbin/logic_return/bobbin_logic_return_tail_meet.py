"""Generate fixed-clock cursor pairs for the valuation and two-register searches."""
from argparse import ArgumentParser
from os.path import commonprefix

from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import ENTER, LEAVE
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import suffixes


DROP = Op(0, 0, 0, 3)
MODES = {
    'scale': (Op(1, 1, 0, 3), Op(0, 0, 1, 1), DROP),
    'strip': (DROP, None, None),
}


def phases(mode):
    for i, s in enumerate(suffixes(MODES[mode])):
        yield LEAVE[i]+s, ENTER[i][1:]+s+'0'


def rotate(position):
    """Intersect the two-arm constraints shared by the four exchange codes."""
    from research.bobbin.logic_return.bobbin_logic_return_rotate import CODES, paths

    if position not in ('middle', 'last'):
        raise ValueError('expected middle or last')
    pairs = [[(x+'1', p+'3') if position == 'middle' else (p, e)
              for _, x, p, e in paths(mode)] for mode in CODES]
    common = [[commonprefix([z[i][k] for z in pairs]) for k in range(2)]
              for i in range(2)]
    width = min(len(s) for ab in common for s in ab)
    return [(a[:width], b[:width]) for a, b in common]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=[*MODES, 'middle', 'last'])
    args = parser.parse_args()
    pairs = phases(args.mode) if args.mode in MODES else rotate(args.mode)
    for a, b in pairs:
        print(a, b)


if __name__ == '__main__':
    main()
