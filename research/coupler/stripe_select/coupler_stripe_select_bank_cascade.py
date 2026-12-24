"""Follow the first emitted commands through a chain of physical taps."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    PROGRAM, TAPS, Put, field, seed,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Passage:
    pulse: int
    arrivals: tuple
    emissions: tuple
    commands: tuple
    prior: tuple
    masks: tuple


def setup(example):
    if example == "compiled":
        # Start with the same finite load as the two-link replay, on a=0,b=0,c=1.
        code = PROGRAM+(Put(1, 0, 0),)
        low = (1, 1)
        t = field(code, low)[1]
        return seed(code, low, 1), TAPS, 4, t+32
    if example == "small":
        return Row("11"), (8, 29, 400), 2, 1024
    if example == "four":
        return Row("11"), (8, 29, 400, 87867), 2, 200000
    raise ValueError("choose compiled, small or four")


def traces(row, ranks, stride, start, count, backend):
    # Each next search is bounded by one local half-period plus one tick.
    # Read every tick in each resulting interval, including the post-write cells.
    lo, hi = start, start+stride*count
    keys = []
    for i, j in enumerate(ranks):
        hi += (stride << i)+1
        keys.extend((t, j) for t in range(lo, hi+4))
        if i+1 < len(ranks):
            dt = 2+(ranks[i+1]-j-5)//2
            lo += dt
            hi += dt
    keys.sort()
    engine, rows = sample(row, ((t, j-t-2, 8) for t, j in keys), backend)
    return engine, {k: tuple(map(int, r)) for k, r in zip(keys, rows, strict=True)}


def follow(data, ranks, stride, pulse):
    arrivals, emissions, commands, prior, masks = [], [], [], [], []
    u = pulse
    for i, j in enumerate(ranks):
        arrivals.append(u)
        feed, guard, old, high = data[u, j][:4]
        if guard or not high or data[u+1, j][2] != (feed ^ old):
            raise AssertionError(("inexact arrival", j, u))
        prior.append(old)
        if i:
            masks.append(commands[-1] ^ feed)
        v = u+1
        while data[v+1, j][5:7] != (0, 1):
            if v > u+(stride << i):
                raise AssertionError(("no marker", j, u))
            v += 1
        q = data[v, j][2]
        if data[v+2, j][5:] != (q, q, 1) or data[v+3, j][7] != 1-q:
            raise AssertionError(("no emission", j, v))
        emissions.append(v)
        commands.append(q)
        if i+1 < len(ranks):
            gap = ranks[i+1]-j
            port = j+4-(gap % 2)
            flight = (gap-5)//2
            if port+2*flight+2 != ranks[i+1] or data[v+2, j][port-j+2] != q:
                raise AssertionError(("flight", j, v))
            u = v+2+flight
    return Passage(pulse, tuple(arrivals), tuple(emissions), tuple(commands),
                   tuple(prior), tuple(masks))


def check_table(data, ranks, paths, channel, n):
    """Net update table indexed by the next lower emitted word, low bit first."""
    dates = "arrivals" if channel == "prior" else "emissions"
    table = {}
    seen = set()
    for a, b in zip(paths, paths[1:]):
        u, v = getattr(a, dates)[n], getattr(b, dates)[n]
        if u > v:
            raise AssertionError(("reversed order", channel, n, u, v))
        r, out = getattr(a, channel)[n], getattr(b, channel)[n]
        diff = r ^ out
        if diff != sum(data[t, ranks[n]][0] for t in range(u, v)) % 2:
            raise AssertionError(("pulse parity", channel, n, u, v))
        key = sum(bit << i for i, bit in enumerate(b.commands[:n]))
        if table.setdefault(key, diff) != diff:
            raise AssertionError(("inconsistent truth table", channel, n, key))
        seen.add((key, r))
    if len(seen) != 2 << n or sum(table.values()) % 2 != 1:
        raise AssertionError(("coverage or parity", channel, n))
    return tuple(table[i] for i in range(1 << n))


def groups(data, ranks, paths, channel, n):
    """Find the translated trials of a net XOR, then check every operand pair."""
    step = 1 << n
    hits = []
    for k in range(step):
        durations, inputs, signs, signals = set(), set(), set(), set()
        for e in range(4):
            i = k+step*e
            a, b = paths[i:i+2]
            u, v = a.arrivals[n+1], b.arrivals[n+1]
            q, r = a.commands[n], getattr(a, channel)[n+1]
            durations.add(v-u)
            inputs.add((q, r))
            signs.add(q ^ r ^ getattr(b, channel)[n+1])
            signals.add(tuple(data[t, ranks[n+1]][0] for t in range(u, v)))
            delay = a.pulse-paths[k].pulse
            if (a.emissions[n] != paths[k].emissions[n]+delay or
                    b.emissions[n] != paths[k+1].emissions[n]+delay or
                    b.commands[:n] != paths[k+1].commands[:n]):
                raise AssertionError(("misaligned translation", channel, n, k))
        if len(inputs) != 4 or len(durations) != 1:
            raise AssertionError(("trial structure", channel, n, k))
        if len(signs) == 1:
            if channel == "prior" and len(signals) != 2:
                raise AssertionError(("no change in physical pulses", n, k))
            hits.append((k, durations.pop(), signs.pop()))
    if not hits:
        raise AssertionError(("no net XOR", channel, n))
    return tuple(hits)


def replay(example="compiled", backend="auto"):
    row, ranks, stride, start = setup(example)
    count = (2 << len(ranks))+1
    engine, data = traces(row, ranks, stride, start, count, backend)
    triggers = [t for t in range(start, start+stride*count) if data[t, ranks[0]][0]]
    if len(triggers) != count or any(b-a != stride for a, b in zip(triggers, triggers[1:])):
        raise AssertionError("unexpected root pulses")
    paths = [follow(data, ranks, stride, t) for t in triggers]
    if example == "compiled":
        if paths[0].commands != (0, 1, 1) or any(any(p.masks) for p in paths):
            raise AssertionError("unexpected compiled transfer")
    tables, trials = {}, {}
    for n in range(len(ranks)):
        for a, b in zip(paths, paths[1 << n:]):
            if a.commands[n] == b.commands[n] or b.emissions[n]-a.emissions[n] != stride << n:
                raise AssertionError(("emission half-period", n))
        tables["commands", n] = check_table(data, ranks, paths, "commands", n)
        if n:
            tables["prior", n] = check_table(data, ranks, paths, "prior", n)
            for channel in ("prior", "commands"):
                trials[channel, n] = groups(data, ranks, paths, channel, n-1)
    return engine, paths, tables, trials


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--example", choices=("compiled", "small", "four"), default="compiled")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, paths, tables, trials = replay(args.example, args.backend)
    print(engine, len(paths), "trigger pulses")
    for key, table in tables.items():
        print(*key, "".join(map(str, table)), "XOR trials", trials.get(key, ()))
    print("first path", paths[0])


if __name__ == "__main__":
    main()
