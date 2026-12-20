"""Repeatedly emit ages from one seed on a single ordinary five-rule source run."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits, run
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

FEED = '010044404'
EXIT = '340421244'
SEED = '21343344104141012'
EMPTY = State(0, ())


def block(ages):
    ages = tuple(ages)
    if any(a < 0 for a in ages):
        raise ValueError('ages must be nonnegative')
    return ''.join('0'*a+'1' for a in ages)


class Printer(Compiler):
    def install(self, ages, passes, after=EMPTY):
        q, data = after
        if passes < 1 or q not in range(5):
            raise ValueError('expected at least one pass and a cursor from 0 to 4')
        target = (FEED*passes)[1:]+str(q)
        clock = self.convert(EXIT*passes, target, self.text(digits(data)))
        raw, _, fill = binary_encoder(self.pool)
        body = self.pool.join(self.text(block(ages)), self.text(SEED), clock)
        return raw, fill(body)


def replay(ages, passes, after=EMPTY):
    return run(*Printer().install(ages, passes, after), 9*passes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('passes', type=int)
    parser.add_argument('ages', nargs='*', type=int)
    args = parser.parse_args()
    print(replay(args.ages, args.passes))


if __name__ == '__main__':
    main()
