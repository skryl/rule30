"""Compare a physical tap edit with an untouched passive terminal strip."""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin, tap, upper
from research.forward_loom.duel.forward_loom_duel import replay
from research.forward_loom.history.forward_loom_history import label
from research.general.rule30.rule30 import Program


def residue(length, bias, m, bit, k):
    """The observed digit expression in Tuned.balance, before reducing."""
    bump = 262143 << (115+42*m)
    lead = 0 if bit else 134217727 << 31
    return (label(length, bias, m)+2*(bump+lead)) % (1 << k)


def agrees(clock, width, x, address, word):
    precision = address+3*len(word)+3
    if width < precision:
        raise ValueError("too few taps")
    lo = tap(clock, width)
    high = (1 << (clock.edge-lo+1))-1
    skip = (1 << (tap(clock, precision)-lo+1))-1
    expected = upper(clock, width, launch(address, word))
    return (x ^ expected) & (high ^ skip) == 0


def contrast(address=3, word="10"):
    """Small raw clock followed by a separate Duel contact replay."""
    if not word.startswith("1") or not 0 <= address <= 6 or len(word) > 2:
        raise ValueError("choose a small positive example")
    q = raw_origin(Program(("1", "0")))
    k = 15
    actual = upper(q, k, launch(address, word))
    pos = tap(q, address+1)-tap(q, k)
    edited = actual ^ (1 << pos)
    assert actual >> (pos+1) == edited >> (pos+1)
    assert agrees(q, k, actual, address, word)
    for j in range(7):
        for w in ("1", "10", "11"):
            assert not agrees(q, k, edited, j, w)
    suffix = bin(actual >> (pos+1))[2:][::-1]
    bit = actual >> pos & 1
    return tuple(replay(bit, bit, b, suffix)[1] for b in (bit, 1-bit))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--address", type=int, default=3)
    parser.add_argument("--word", default="10")
    args = parser.parse_args()
    print("first hits before and after diagnostic", contrast(args.address, args.word))
