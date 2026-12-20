"""Read two operands, transfer every timer unit and test the resulting sum."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_reel.bobbin_logic_reel import MASKS, digits
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, deposit
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

TRIGGER = digits('4123114120444224241112')
PULSE = digits('2000220022002000220202')
SELECT = digits('342200012202444111444433243033')
LEAVE = digits('342202112102444111444433243033')


def key(target):
    """A steering key entered at cursor 3. Each 0 will store a 22-letter pulse."""
    q, word = target
    if q not in range(5) or any(i not in range(5) for i in word):
        raise ValueError('expected digits from 0 to 4')
    p = 3
    for d in word:
        yield from (0,)*((d-1-p) % 5)
        yield 1
        p = (d-1) % 5
    yield from (0,)*((q-p) % 5)


def store(target):
    return tuple(i for bit in key(target) for i in ((0,) if bit else PULSE))


def timer(y):
    if y < 0:
        raise ValueError('negative timer')
    return deposit(15*y, TRIGGER)


def program(d, target):
    p, word = target
    if d not in range(5) or p not in range(5) or any(i not in range(5) for i in word):
        raise ValueError('expected digits from 0 to 4')
    q = (d+1) % 5
    return State(3, convert(LEAVE+(q,), SELECT[1:]+(q, p), word))


def trial(mask):
    if mask not in range(32):
        raise ValueError('expected a five-bit mask')
    return program(3, State(0, MASKS[mask]))


def load(target, x, y):
    """One timer, an accumulator with a marker, and a separate program."""
    if min(x, y) < 0:
        raise ValueError('negative operand')
    raw = Binary()
    slots = [raw.literal(w) for w in SLOTS]
    cards = raw.chain(slots[i] for i in PULSE), slots[0]
    data = raw.chain(slots[i] for i in timer(y))
    value = raw.chain([slots[1]]*(5*x)+[slots[4]])
    code = raw.chain(cards[i] for i in key(target))
    return raw, raw.chain((data, value, code, raw.literal('0000')))


class Report(NamedTuple):
    length: int
    commands: int
    sweeps: int
    decision: int
    result: str
    final_highs: int
    peak_nodes: int


def replay(mask, x, y):
    """Use raw appendants. Check the sum at the readout without changing any bit."""
    raw, node = load(trial(mask), x, y)
    size, t, peak = raw.length[node], 0, len(raw.nodes)
    decision = 0
    for step in range(15*y+48):
        if step == 15*y+42:
            actual = scan(t, raw.bits(node))
            if actual != State(0, (3,)*(x+y)+MASKS[mask]):
                raise AssertionError('wrong sum or mask')
            decision = t
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += width
    final = scan(t, raw.bits(node))
    if not final.ones:
        result = 'no highs'
    elif final.write == 4 and 3 not in final.ones and any(d != 1 for d in final.ones):
        result = 'growing'
    else:
        raise AssertionError('unexpected final queue')
    if bool(mask & (1 << ((x+y) % 5))) != (result == 'no highs'):
        raise AssertionError('wrong branch')
    return Report(size, t, step+1, decision, result, len(final.ones), peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--x', type=int, default=2)
    parser.add_argument('--y', type=int, default=3)
    parser.add_argument('--mask', type=int, default=1)
    args = parser.parse_args()
    print(replay(args.mask, args.x, args.y))


if __name__ == '__main__':
    main()
