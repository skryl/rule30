"""An open stationary receiver for three consecutive highs at phases 26,23,26.

One raw final-decision demo starts in state two. It has already been given
the first two matches. The initial eastern continuation determines whether
the third high occurs. Both current and following alarms are sampled.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.track_chime.beat.track_chime_beat import SLOT, START, gate, pad, subslot

BLOCK = 2*SLOT


def advance(state, phase):
    if state == 3:
        return 3
    if phase == 26:
        return 3 if state == 2 else 1
    return 2 if phase == 23 and state == 1 else 0


def focus(phase, j):
    if j % 2 == 0:
        return 2
    return 0 if phase == 26 else 1


def encode(r, state):
    return 6 if state == 3 else (5, 9, 4, 12)[(state-r) % 4]


def recover(phase, r, label):
    if label == 5:
        return 3
    if label == gate.HIGH:
        return advance(r, phase)
    return (r+{11: 1, 13: 2, 12: 3}.get(label, 0)) % 4


def parameters(m):
    phase = (BLOCK*(m//2)) % 35
    next_phase = (BLOCK*((m+1)//2)) % 35
    return phase, focus(phase, m), focus(next_phase, m+1)


@lru_cache(maxsize=70)
def table(phase, r, q):
    permutation = tuple(map(pad, range(16)))
    return tuple(permutation.index(encode(q, recover(phase, r, i))) for i in range(16))


def replay(m=66, state=2, east="001", *, backend="auto"):
    if state not in range(4) or m < 0:
        raise ValueError("expected a nonnegative subslot and a state in 0..3")
    params = parameters(m)
    return subslot(params, state, east, backend, table(*params), encode, advance, 3,
                   after=table(*parameters(m+1)))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--slot", type=int, default=66)
    cli.add_argument("--state", type=int, choices=range(4), default=2)
    cli.add_argument("--east", default="001")
    args = cli.parse_args()
    engine, contact, state, alarm, following = replay(args.slot, args.state, args.east)
    print(engine, "ticks", SLOT, "phase and pins", parameters(args.slot))
    print("contact", contact, "output state", state)
    print("alarm samples", START, alarm, SLOT+START, following)
