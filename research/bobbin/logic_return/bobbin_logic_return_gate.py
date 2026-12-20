"""Two independent input fields generate the pulse at a common packet."""
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder, decoder, packets
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool, image, key
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, scan


class Result(NamedTuple):
    width: int
    marker_index: int
    packet_length: int
    commands: int
    phase: int
    tape: str


def build(x, y, p, q):
    """The decoder and both program entries are independent of the operands."""
    if set(x+y) - {'0', '1'} or p not in (0, 1) or q not in (0, 1):
        raise ValueError('binary X/Y programs and binary control fields required')
    pool = Pool()
    packet = packets(pool)(pool.leaf(key(1, 0, image(x))), pool.leaf(key(1, 0, image(y))))
    pulse = pool.leaf('3')
    before = 0, pool.pair(pulse, packet)
    after = 0, pool.pair(packet, pulse)
    front = decoder(pool, (after, after, before, after), 2)
    controller = pool.join(front, pool.node(1, (q,)*4), pool.node(0, (p,)*2))
    raw, _, encode = binary_encoder(pool)
    return raw, raw.join(encode(controller), raw.literal('0'))


def replay(x, y, p, q):
    raw, node = build(x, y, p, q)
    size, t = raw.length[node], 0
    for i in range(1, 25):
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        t += width
        if i == 15:
            state = scan(t, raw.bits(node))
            if state.write != 0 or state.ones.count(3) != 1:
                raise AssertionError('missing single generated high at residue 3')
            pos, length = state.ones.index(3), len(state.ones)-1
    return Result(size, pos, length, t, t % 5, raw.bits(node))


def main():
    x, y = '10', '1001'
    for p in (0, 1):
        for q in (0, 1):
            result = replay(x, y, p, q)
            if result.phase or result.tape != load(y if p and q else x):
                raise AssertionError('incorrect continuation')
            print(p, q, result)


if __name__ == '__main__':
    main()
