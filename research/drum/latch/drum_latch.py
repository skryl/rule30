"""Active Tern feedback with a chosen delay and automatic repetition."""

from argparse import ArgumentParser

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


E = (176065, 450835, 278988)
U = (114558, 131790, 308854)
V = (356481, 385688, 328424)
W = (491797, 357071, 110019)
R = (351317, 133062, 107915)
D = (495225, 427838, 429771)
H = (509369, 162084, 191758)
WAIT = E + U + V + W + R
SEND = E + U + V + D + H + V + W + R
PACKETS = (78, 238, 26, 50, 178)


def install(n, start, rounds, left="0", right="0"):
    if n < 0 or start not in (0, 1) or rounds < 1:
        raise ValueError("expected a nonnegative wait, a bit, and positive rounds")
    tape = strip((WAIT*n + SEND)*rounds)
    seed = (626, 1426)[start]
    return Row(tape + f"{seed:011b}"[::-1], -3-len(tape), left, right)


def replay(n, start, rounds, backend="auto", left="0", right="0"):
    """One ordinary run plus independent trials with one changed lamp."""
    row = install(n, start, rounds, left, right)
    period = 8+5*n
    lag = 4+5*n
    count = period*rounds
    pins = [(39*k, -1-18*k, 1) for k in range(count+1)]
    states = [(39*k, -18*k, 8) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(pins+states+lamps)
    name, data = sample(row, windows, backend)
    raw = {loc: int(bits[::-1], 2) for loc, bits in zip(windows, data)}
    phase = [PACKETS.index(raw[loc]) for loc in states]
    for k in range(count):
        r, i = divmod(k, period)
        pin = raw[pins[k]]
        bit = start ^ (r % 2)
        if not i and phase[k] != 4*bit:
            raise AssertionError(("incorrect starting phase", k))
        if pin != (bit if i == lag else 0):
            raise AssertionError(("incorrect pin", k))
        if raw[lamps[k]] != (not pin and phase[k] == 4):
            raise AssertionError(("incorrect lamp", k))
        nxt = (0, 1, 4, 3, 2)[phase[k]] if pin else (phase[k]+3) % 5
        if nxt != phase[k+1]:
            raise AssertionError(("incorrect transition", k))
    arrivals = [pins[period*r+lag] for r in range(rounds)]
    values = [raw[p] for p in arrivals]
    trials = 0
    for r in range(rounds):
        for k in range(n+1):
            lamp = lamps[r*period+5*k]
            if raw[lamp] != values[r]:
                raise AssertionError(("incorrect copy", lamp))
            _, revised = sample(row, arrivals[r:], backend, flip=lamp[:2])
            if [int(v) for v in revised] != [1-v for v in values[r:]]:
                raise AssertionError(("lost intervention", lamp))
            trials += 1
    return name, count, values, trials


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, default=1)
    cli.add_argument("--start", type=int, default=0, choices=(0, 1))
    cli.add_argument("--rounds", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("backend, blocks, arrival bits, independent single-flip trials")
    print(replay(args.n, args.start, args.rounds, args.backend))
