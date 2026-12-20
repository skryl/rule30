"""One raw bit selects a whole successor. A separate bank returns across calls."""
from argparse import ArgumentParser
from functools import cache

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_subst import block
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import write
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits, run
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import single


def encode(w):
    return ''.join(map(str, single(digits(w))))


TRIGGER = encode('1232132233230031113203012302223')+'3333'
START = encode('0203110301')
FINISH = encode('1114413432223000031034243331000')+'3333'
HOOK = write(1, 4, FINISH)
CURSOR = (4, 1)


def delay(bit):
    if bit not in (0, 1):
        raise ValueError('expected one selector bit')
    return 8+3*bit


def install(arms, bit, count=None):
    c = Compiler()
    delay(bit)
    code = c.text(block(arms))
    if count is None:
        tail = c.text(TRIGGER)
    else:
        if count < 0:
            raise ValueError('negative count')
        tail = c.pool.join(c.text(START), c.pool.copies(c.text('2'), count), c.text(FINISH))
    raw, _, fill = binary_encoder(c.pool)
    left = raw.join(fill(code), raw.literal('000'))
    pin = raw.literal(str(int(bit)))
    root = raw.chain((left, pin, raw.literal('0'), fill(tail), raw.literal('0000')))
    return raw, root, raw.length[left]


def launch(arms, bit, count=None):
    raw, node, _ = install(arms, bit, count)
    return run(raw, node, delay(bit))


def replay(programs, bit):
    """The complete binary queue and command phase after the first program sweep."""
    arms = tuple(write(0, *scan(0, w)) for w in programs)
    raw, root, _ = install(arms, bit)
    elapsed = 0
    for _ in range(delay(bit)+2):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return elapsed, raw.bits(root)


def issue(branches, selector, increment):
    if increment < 0:
        raise ValueError('negative increment')
    delay(selector)
    return HOOK+block(branches)+'3'*selector+START+'2'*increment


def partial(raw, root, phase, length):
    """Consume a literal prefix of the queue and append its actual offspring."""
    def split(node, n):
        if n == raw.length[node]:
            return node, 0
        if n == 0:
            return 0, node
        a, b = raw.nodes[node]
        if n <= raw.length[a]:
            left, mid = split(a, n)
            return left, raw.join(mid, b)
        mid, right = split(b, n-raw.length[a])
        return raw.join(a, mid), right

    prefix, suffix = split(root, length)
    out, emitted = raw.sweep(prefix, phase)

    @cache
    def retain(node):
        if node < 3:
            return node
        a, b = raw.nodes[node]
        return out.join(retain(a), retain(b))

    return out, out.join(retain(suffix), emitted)


def twice(branches, selectors, increments, bit, count):
    # Prepare both continuations independently of the live count and input bit.
    arms = tuple(write(CURSOR[b], 1, issue(branches[b], selectors[b], increments[b]))
                 for b in range(2))
    raw, root, _ = install(arms, bit, count)
    elapsed = 0
    for _ in range(delay(bit)+1):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    # Each hook high comes from one 0 between five 3s, giving ten literal bits.
    raw, root = partial(raw, root, elapsed % 5, 10*len(HOOK))
    elapsed += 10*len(HOOK)
    for _ in range(delay(selectors[bit])):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return elapsed, read(raw, root, elapsed)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('off')
    parser.add_argument('on')
    parser.add_argument('--count', type=int)
    args = parser.parse_args()
    print(launch((args.off, args.on), args.bit, args.count))


if __name__ == '__main__':
    main()
