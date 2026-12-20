"""An arbitrary finite line of five-rule senders sorted by private deadlines."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_reel.bobbin_logic_reel import MASKS, digits
from research.bobbin.logic_return.bobbin_logic_return_adder import (
    ARRIVAL, EMISSION, INCOMING, OUTGOING, Adder,
)
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_race import program, read
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import single
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE

PATHS = ('4'*6, INCOMING, OUTGOING)
EXTRA = ('4'*23, ARRIVAL[6:], EMISSION[6:])
# One extra sweep via Drift.single decodes each entry at cursor four.
# At cursor three it decodes the same word rotated by four, modulo five.
RAW = (
    (
        '33322233332221111233331122223213333111123302223331111222232213222333311233343113033311131111411114332223333222233343413232233',
        '33322233332221111233331122223213333111123302233332133331111222233233311112132223333112232122223022223333222233332223212232233',
        '333222333322211112333311222232132220333322221232333111121332222333311112333313221111023233332223333122221111323333222213222212222022122322303333222233',
        '333222333322211112333311222232132220333322221122233331322233331123233331332222333112222321113233314111411114332223333222233343413232233',
        '33322233332221111233331122223213333111123302223331111232211113233332222112111122220111233331112322122112223222333322211233331114313333111141211114222230222233343413232233',
    ),
    (
        '3332223333222111123333112222321333311112330222333322223333222111101233331321114311333133133331131111323331141211114222230222233343413232233',
        '33322233332221111233331122223211132333132222111323332222333311114311114111140222233334311413222021112223333143111133331111333343111122211114222230222233343413232233',
        '333222333322211112333311222232133331111233022233332222333322211110111133233321122233331132222111121221111323333222332222333312122322303333222233',
        '3332223333222111123333112222321232233331123333111321222021112222333133213233332223313332222110233331431133331113132333111141211114222230222233343413232233',
        '333222333322211112333311222232132220333322221122233331322233331121111032211122220023333143111333131133331111331333313111133331141211114222230222233343413232233',
    ),
    (
        '33322233332221111233331122223213222033332222122220221230233331333',
        '3332223333222111123333112222132132220333322221222022122322303333222233',
        '33322233332221111233331113222303332222113222022122322303333222233',
        '333222333322223333111132333313222333311132232222333311113233332222132222333133233313232233',
        '333222333322211112333311222232132220333322221222202333313122322303333222233',
    ),
)
PACKETS = tuple(tuple(single(digits(w)) for w in bank) for bank in RAW)


class Event(NamedTuple):
    date: int
    bit: int
    mask: int


EXAMPLE = (Event(0, 1, 0), Event(2, 0, 2), Event(1, 1, 31))


class Bus(Adder):
    """Use shared descriptions of residue words until final binary installation."""

    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in PACKETS]
        self.timer = cache(self._timer)

    def listen3(self, words):
        low, east, west = words
        return self.pool.join(self.sub(low, 0), self.sub(east, 1), self.sub(west, 2))

    def delay(self, low, east, west):
        return self.listen3(self.convert(s, s, w) for s, w in zip(EXTRA, (low, east, west)))

    def _timer(self, date, bit, code, others):
        if date == 0:
            data = self.pool.pair(code if others == 0 else 0, self.pool.leaf('1'*bit))
            return self.convert(ARRIVAL, EMISSION, data)
        idle = self.timer(date-1, bit, code, others)
        pulse = self.timer(date-1, bit, code, max(0, others-1))
        return self.delay(idle, pulse, pulse)

    def sender(self, event, others):
        if event.date < 0 or event.bit not in (0, 1) or others < 0:
            raise ValueError('expected a nonnegative date and count, and a payload bit')
        code = self.convert(INCOMING, OUTGOING, self.text(program(event.mask)))
        return self.timer(event.date, event.bit, code, others)

    def compose(self, nodes):
        raw, _, binary = binary_encoder(self.pool)
        return raw, raw.chain([binary(node) for node in nodes]+[raw.literal('0000')])


def load(events):
    """Each installer sees just its own event and the count of other senders."""
    compiler = Bus()
    return compiler.compose(compiler.sender(e, len(events)-1) for e in events)


def rotate(raw, node, t, count):
    """Replay a partial sweep through count highs. Emit only actual appendants."""
    present = [False, False, True]
    for a, b in raw.nodes[3:]:
        present.append(present[a] or present[b])
    todo, emitted = [node], []
    while len(emitted) < count:
        u = todo.pop()
        if not present[u]:
            t += raw.length[u]
        elif u == 2:
            emitted.append(raw.literal(TABLE[t % 5]))
            t += 1
        else:
            a, b = raw.nodes[u]
            todo.extend((b, a))
    return raw.chain(todo[::-1] + emitted), t


class Report(NamedTuple):
    bits: int
    commands: int
    sweeps: int
    circulated: int
    register: int
    mask: int
    result: str
    peak_nodes: int


def replay(events=EXAMPLE):
    """Sort the dates only in the reference check. Run ordinary binary rules throughout."""
    if not events or len({e.date for e in events}) != len(events):
        raise ValueError('expected a nonempty list of distinct dates')
    raw, node = load(events)
    length, t, peak = raw.length[node], 0, len(raw.nodes)
    order = sorted(events, key=lambda e: e.date)
    value = 0
    for event in order:
        value = 2*value+event.bit
    last = order[-1]
    target = program(last.mask)
    finish = 29*(last.date+1)
    for k in range(finish+27):
        if k == finish:
            # Every key starts with 3. Detect the leading register by its actual digits.
            released = read(raw, node, t)
            lead = next(i for i, d in enumerate(released.ones) if d != 1)
            node, t = rotate(raw, node, t, lead)
        if k == finish+6 and read(raw, node, t) != State(4, target+(4,)*value):
            raise AssertionError('wrong sorted value or continuation')
        if k == finish+21 and read(raw, node, t) != State(value % 5, MASKS[last.mask]):
            raise AssertionError('wrong mask or residue')
        size = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += size
    final = read(raw, node, t)
    if not final.ones:
        result = 'no highs'
    elif final.write == 4 and 3 not in final.ones and any(d != 1 for d in final.ones):
        result = 'growing'
    else:
        raise AssertionError('unexpected final state')
    if bool(last.mask & (1 << (value % 5))) != (result == 'no highs'):
        raise AssertionError('wrong outcome')
    return Report(length, t, finish+27, lead, value, last.mask, result, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--event', type=int, nargs=3, action='append', metavar=('DATE', 'BIT', 'MASK'))
    args = parser.parse_args()
    print(replay(tuple(Event(*row) for row in args.event) if args.event else EXAMPLE))


if __name__ == '__main__':
    main()
