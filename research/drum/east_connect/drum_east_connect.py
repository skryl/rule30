"""A single remote bit supplies a complete Pitch Carry register."""

from argparse import ArgumentParser

from research.drum.east.drum_east import STATES
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import TURN, instructions, next_pair, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ROUTE = (
    132211, 344876, 308449, 482233, 196690, 225374, 334875, 272475, 27321,
    91300, 452853, 357030, 502548, 175005, 331733, 248210, 407031, 113901,
    433845, 132900, 295509, 137515, 453255, 282688, 22472, 185695, 338421,
    181198, 67001, 342462, 461650, 131996, 80703, 26621, 147104, 118029,
    298113, 423114, 387209, 109292, 350086, 284263, 313547, 231782, 323610,
)
MASK = (1 << 228) - 1


def commands(m, size, policy):
    if m < 0:
        raise ValueError("expected a nonnegative delay")
    return (TURN,)*(15+30*m) + ROUTE + instructions(size, policy)


def install(m, bit, size, policy, left="0", right="0"):
    """Only site 209 varies with bit. The right exterior starts at 216."""
    if bit not in (0, 1):
        raise ValueError("expected one input bit")
    west = strip(commands(m, size, tuple(policy)))
    register = (STATES[1] ^ (bit << 221)) & MASK
    return Row(west+f"{register:0228b}"[::-1], -12-len(west), left, right)


def replay(m, bit, size, policy, backend="auto", left="0", right="0"):
    """Ordinary orbit and one separate comparison with a launch flip."""
    policy = tuple(policy)
    row = install(m, bit, size, policy, left, right)
    seq = commands(m, size, policy)
    controls = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    clocks = [(65*i, -12-30*i, 228) for i in range(1, 4+6*m)]
    launch = (348+390*m, 50-180*m)
    source = (*launch, 1)
    landing = (launch[0]+393, launch[1]-393, 1)
    span = 20*size
    entry = 20+10*m
    pins = [(39*k, -12-18*k, 20)
            for k in range(entry, entry+span*len(policy)+1, span)]
    lamps = [(39*k+8, -1-18*k, 1)
             for j in range(len(policy))
             for k in range(entry+span*j+2, entry+span*(j+1)-5)
             if (k-entry) % 5 in (2, 4)]
    windows = sorted(controls + clocks + [source, landing] + pins + lamps)
    if row[209] != bit:
        raise AssertionError("incorrect input site")
    branches = []
    for f in (0, 1):
        name, data = sample(row, windows, backend, flip=launch if f else None)
        raw = {u: int(word[::-1], 2) for u, word in zip(windows, data)}
        if tuple(raw[u] for u in controls) != seq:
            raise AssertionError(("unread control changed", f))
        for i, u in enumerate(clocks):
            if raw[u] != STATES[bit ^ (i & 1)] & MASK:
                raise AssertionError(("eastern state", i))
        if raw[source] != bit or raw[landing] != bit ^ f:
            raise AssertionError(("launch or landing", f))
        q, b = 1, bit ^ f
        history = []
        for j, u in enumerate(pins):
            if raw[u] != seed(q, b):
                raise AssertionError(("register", f, j, raw[u], seed(q, b)))
            history.append((q, b))
            if j == len(policy):
                break
            for i in range(0, span-5, 5):
                for r in (0, 1):
                    k = entry+span*j+i+(2 if r else 4)
                    if raw[39*k+8, -1-18*k, 1] != (b and q == r):
                        raise AssertionError(("lamp", f, j, i, r))
            q, b = next_pair(*policy[j], q, b)
        branches.append(tuple(history))
    return name, launch, (pins[0][0], pins[0][1]+11), tuple(branches)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=1)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("backend, launch, first Carry pin, ordinary and launch-toggle pairs")
    print(replay(args.delay, args.bit, args.size, ((1, 0),)*args.slots, args.backend))
