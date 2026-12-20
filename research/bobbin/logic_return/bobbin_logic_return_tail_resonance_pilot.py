"""Select a substitution by running the small controller once or twice."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import write
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import run
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_twice import (
    CONTROL, UNIT,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert

BASE = (
    ('21111003333000311100041222201', '10001110000201412211110122111'),
    ('30030110033223011210113223031331111', '330110003113443331111000331113111411'),
)


def packets():
    return tuple({d: ''.join(map(str, convert((4, 1), (4, 1), tuple(map(int, word)))))
                  for d, word in zip('03', row)} for row in BASE)


def panel(c, rules, cursors, word):
    """Assemble the common binary payload without loading the pilot."""
    if len(rules) != 2 or len(cursors) != 2 or any(p not in range(5) for p in cursors):
        raise ValueError('two tables and two cursors required')
    pool = c.pool
    parts = tuple({d: c.text(write(0, 0, packet)) for d, packet in choices.items()}
                  for choices in packets())

    def token(i, x):
        v = rules[i][x]
        if set(v)-set('01234'):
            raise ValueError('expected high positions from 0 through 4')
        return write(3, 3, write(3, 3, v))

    def encode(pair):
        return pool.join(*(parts[i][d] for i, v in enumerate(pair) for d in v))

    end = encode(tuple(write(3, 2, write(3, (p-1) % 5, '')) for p in cursors))
    cells = {x: encode((token(0, x), token(1, x))) for x in set(word)}
    return pool.join(*(cells[x] for x in word), end)


def install(c, payload, n):
    if n not in (3, 8):
        raise ValueError('pilot takes three or eight units')
    high = c.pool.join(payload, c.text(CONTROL), c.pool.copies(c.text(UNIT), n))
    raw, _, fill = binary_encoder(c.pool)
    return raw, fill(high)


def compare(rules, cursors, word):
    c = Compiler()
    payload = panel(c, rules, cursors, word)
    return tuple(run(*install(c, payload, n), k) for n, k in ((3, 9), (8, 15)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', help='word over a and b')
    args = parser.parse_args()
    if set(args.word)-set('ab'):
        parser.error('expected only a and b')
    rules = ({'a': '02', 'b': '1'}, {'a': '4', 'b': '30'})
    for result in compare(rules, (2, 1), args.word):
        print(result)


if __name__ == '__main__':
    main()
