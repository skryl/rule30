"""Flip either raw tap at an arbitrarily late high-high Chime contact."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.tempo.field_carry_alto.compass_bell_crest_tempo_field_carry_alto import (
    PERIOD, STATION, WINDOW, chime, digits, hits, install, tape, word as cycle_word,
)
from research.hidden_tile.mast.hidden_tile_mast import SIGNAL
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def stream(controls, turns):
    """Run the literal tag program with a deque, retaining only the paired readings."""
    queue = deque(chime.recur.literal(controls))
    phase = 0
    t = 0
    at = 96*len(controls)+72
    pairs = []
    marks = []
    while len(pairs) < turns or t <= pairs[-1][0]+1:
        if t == at:
            i = len(pairs)
            lane = max(0, i-len(controls)) % 3
            a, b = int(queue[0]), int(queue[1])
            if phase != 8+16*a+2*lane:
                raise AssertionError(("incorrect tag phase", t, phase, i))
            if i >= len(controls) and lane == 0:
                size = 64*(1+(i-len(controls))//3)
                if len(queue) != size:
                    raise AssertionError(("incorrect tape size", t, len(queue), size))
            pairs.append((t, a, b))
            if i < len(controls):
                at += 32 if b else 16
            else:
                at += (34, 18, 12)[lane]
        if queue.popleft() == "1":
            if phase == 25:
                marks.append(t)
            queue.extend(chime.PROGRAM.rules[phase])
        phase = (phase+1) % 32
        t += 1
    if marks != [j+1 for j, a, b in pairs if a and b]:
        raise AssertionError("missed a marked tag step")
    return tuple(pairs)


def scan(column):
    """Scan the one-column clock and report predicate at every ordinary tick."""
    binary(column)
    phases = {cycle_word(s, p)[-14:]: p for s in range(2) for p in range(14)}
    old = {t+91 for t in hits(column, 4)}
    gap = None
    prior = deque()
    shots, reports, losses = [], [], []
    for t, bit in enumerate(column):
        if t >= 14 and bit != column[t-14]:
            if t >= PERIOD+14 and (gap is None or t-gap > PERIOD):
                losses.append(t)
            gap = t
        while prior and prior[0][0]+WINDOW+4 < t:
            prior.popleft()
        if t >= WINDOW and (gap is None or gap < t-WINDOW+14):
            p = phases.get(column[t-13:t+1])
            if p is not None:
                if prior and p != (prior[0][1]+t-prior[0][0]) % 14:
                    raise AssertionError("conflicting raw phase words")
                prior.append((t, p))
        if prior:
            u, q = prior[0]
            p = (q+t-u) % 14
            if p in (12, 3, 8):
                shots.append(t)
            if p == 4 and column[t-1] == "1":
                reports.append(t)
        elif t in old:
            reports.append(t)
    return tuple(shots), tuple(reports), tuple(losses)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    launch: int
    pairs: int
    reports: tuple
    losses: tuple
    spatial: tuple
    flips: tuple


def replay(word, k=3, tap=None, *, prime=False, after=8, backend="auto"):
    """prime requests a separate early trial on a normally cold input."""
    if k < 0 or after < 1 or tap not in (None, "first", "second"):
        raise ValueError("expected a nonnegative trial index, positive tail and a tap name")
    controls = tape(tuple(digits(word)))
    n = len(controls)+1
    cycles = k+1+after
    u = PERIOD*n+9184+55+WINDOW
    t = u+14*k+5
    stop = u+14*cycles
    live = stream(controls, n+1+3*cycles)
    if (live[n+2][1] ^ int(prime)) != 1:
        raise ValueError("expected a high stationary input")
    row = install(controls, backend, stop=stop)
    flips = [(8614, -8577)] if prime else []
    if tap == "first":
        flips.append((t, STATION))
    if tap == "second":
        flips.append((t+1, STATION-2))
    windows = [(j, STATION, 1) for j in range(u)]
    windows.extend((j, STATION-10, 32) for j in range(u, stop))
    mode, samples = sample(row, windows, backend, flips=flips)
    tail = samples[u:]
    column = "".join(samples[:u])+"".join(z[10] for z in tail)
    launches, reports, losses = scan(column)
    if losses != {None: (), "first": (t+1,), "second": (t+3,)}[tap]:
        raise AssertionError(("wrong heartbeat change", losses))
    dates = tuple(u+14*(j//3)+5*(j%3) for j in range(3*cycles))
    if launches != dates:
        raise AssertionError(("incorrect launches", len(launches), len(dates)))
    expected = [PERIOD*i+9319 for i, (_, a, b) in enumerate(live[:n]) if a and b]
    if prime and n != 1:
        raise ValueError("the optional early intervention is for the empty comparison")
    for j, date in enumerate(launches):
        a = int(column[date])
        d = 1 if a else 3
        z = samples[date+d]
        b = int(z[8 if a else 0])
        flag = int(z[4])
        _, x, y = live[n+1+j]
        x ^= prime ^ (tap is not None and date > t)
        if (a, b, flag) != (x, y, x & y):
            raise AssertionError(("wrong data", date, a, b, flag, x, y))
        if x and y:
            expected.append(date+d)
    if reports != tuple(expected):
        raise AssertionError(("wrong reports", reports, expected))
    signal = f"{SIGNAL:019b}"[::-1]
    spatial = tuple(u+j for j, z in enumerate(tail) if z[13:32] == signal)
    count = cycles if tap is None else k
    if spatial != tuple(u+14*i+11 for i in range(count)):
        raise AssertionError(("unexpected Mast words", spatial, count))
    return Result(mode, len(row.data), t, len(launches), reports, losses, spatial, tuple(flips))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--index", type=int, default=3)
    cli.add_argument("--tap", choices=("first", "second"))
    cli.add_argument("--prime", action="store_true")
    cli.add_argument("--after", type=int, default=8)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, args.index, args.tap, prime=args.prime, after=args.after,
                 backend=args.backend))
