"""Generate fixed-clock cursor pairs for the valuation controller search."""
from argparse import ArgumentParser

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


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=MODES)
    args = parser.parse_args()
    for a, b in phases(args.mode):
        print(a, b)


if __name__ == '__main__':
    main()
