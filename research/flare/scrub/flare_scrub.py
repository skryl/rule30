"""A dropped four-cell signal and the regenerated binary head."""

from argparse import ArgumentParser
from research.compass_queue.flare.compass_queue_flare import bit
from research.flare.repeat.flare_repeat import WEST
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

DROP = tuple((5, i) for i in range(175, 179))
VETO = ((9, 183),)


def advance(v, n):
    for t in range(n):
        v = ((v << 1) | int(bit(46+39*t))) ^ (v | (v >> 1))
    return v


def predecessor(v):
    """The only possible preimage with a blank east, restricted to sites >=9."""
    p = 0
    for i in range(v.bit_length()-1, 0, -1):
        x = ((v >> i) ^ ((p >> i) | (p >> (i+1)))) & 1
        p |= x << (i-1)
    return p


def word(prepared, active):
    west = sum(int(bit(47+i)) << i for i in range(143))
    x = west | (0x4c000b8 << 143)
    pin = 1 << 166
    if prepared:
        lower = (1 << 170)-1
        target = advance(x ^ pin, 5) & lower | advance(x, 5) & ~lower
        x = target
        for _ in range(5):
            x = predecessor(x)
        if advance(x, 5) != target:
            raise AssertionError("early cutoff changed the row")
    return x if active else x ^ pin


def board(prepared, active):
    return Row(f"{word(prepared, active):0170b}"[::-1], 9, WEST, "0")

def replay(prepared=False, active=True, flips=(), backend="auto", through=2048):
    row = board(prepared, active)
    events = [(0, 175, 1), (5, 175, 6), (9, 183, 1), (11, 152, 8)]
    engine, values = sample(row, events, backend, flips=flips)
    end = first(row, "00", through, backend, site=2, flips=flips, vertical=True)[1]
    return engine, values, end


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--through", type=int, default=2048)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for prep, on, edits in [(False, False, ()), (True, False, ()),
                             (False, True, ()), (True, True, ()),
                             (False, True, DROP), (False, True, VETO),
                             (True, True, VETO), (False, True, DROP+VETO)]:
        print(hex(word(prep, on)), edits,
              replay(prep, on, edits, args.backend, args.through))
