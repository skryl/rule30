"""Stationary Rule 30 receiver attached to the full moving Dual strip."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.queue_dial.dual.queue_dial_dual import contacts
from research.queue_dial.solo.queue_dial_solo import encode
from research.queue_dial.train.queue_dial_train import phase
from research.queue_dial.tri.queue_dial_tri import MASKS, source
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

GATE = 0x1BE372A
NIBBLES = (0, 5, 7, 10, 11, 13, 7, 10)
VETOES = (("011", 35), ("101", 35), ("011", 24), ("110", 18))


def timer(mask):
    a, b, c = map(int, mask)
    return 112*(491025-131200*a-16368*b-510*(1-c))


def contact(mask, full=False):
    """First actual 75-bit word. Full mode evolves it from the Solo installation."""
    run = source(mask)
    t = timer(mask)
    if t != 112*(age(8, run.generated)-age(0, run.tape)):
        raise AssertionError("wrong launch")
    z, = [x for x in contacts(mask) if x & 15 == NIBBLES[int(mask, 2)]]
    if full and z != walk(encode(mask), t):
        raise AssertionError("wrong ray")
    return z


def station(mask, backend="auto", flip=None, full=False):
    """Resume the exact contact row with the entrance rebased to zero."""
    word = contact(mask, full)
    if flip is not None:
        if (mask, flip) not in VETOES:
            raise ValueError("uncertified edit")
        word ^= 1 << (flip-1)
    z = word << 25 | GATE
    row = Row(f"{z:0100b}"[::-1], 1, phase(2))
    high = source(mask).halt is not None and flip is None
    if high:
        first = 100 if mask.startswith("11") else 178
        packet = first+129
        name, pairs = sample(row, [(t, 0, 2) for t in range(first+1)], backend)
        if pairs.index("01") != first:
            raise AssertionError(("entrance", mask))
        _, data = sample(row, [(t, -41, 2) for t in range(packet)]+[(packet, -41, 17)], backend)
        if "01" in data[:-1] or int(data[-1][::-1], 2) != 2*PACKET:
            raise AssertionError(("pulse", mask))
        return name, timer(mask)+packet+129*(timer(mask)+10)+1
    name, pairs = sample(row, [(t, 0, 2) for t in range(362)]+[(362, 1, 11)], backend)
    if "01" in pairs[:-1] or int(pairs[-1][::-1], 2) not in SAFE:
        raise AssertionError(("closure", mask, flip))
    return name, None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masks", nargs="*", help="three-bit inputs, defaults to all eight")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="evolve moving words from installation")
    args = parser.parse_args()
    for m in args.masks or MASKS:
        print(m, timer(m), station(m, args.backend, full=args.full), flush=True)
        for label, pin in VETOES:
            if m == label:
                print(m, "flip", pin, station(m, args.backend, pin), flush=True)
