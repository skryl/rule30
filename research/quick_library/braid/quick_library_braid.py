"""Read pairs on a right-moving tape and replay contacts with generated data."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits import orbits
from research.quick_library.pulse.quick_library_pulse import evolve
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row


WIDTH = 274
TICKS = 192
DISPLACEMENT = TICKS-WIDTH
FILL = 0x252594B6594B652D9652594B6594965259496525949652D94B6594B652D9652D94B65
LOSS = 0xF03CF3E1C303C00CF87E7C3C0F870C270033E1E70C270000
TAGS = (0x3BC, 0x33C)
PAIRS = ("00", "01", "10", "11")
MARKERS = tuple("100"+"1"*361+bits(tag, 10) for tag in TAGS)


def initial(pair):
    if pair not in PAIRS:
        raise ValueError("each record must be a two-bit string")
    return FILL | (int(pair[0]) << 195) | (int(pair[1]) << 263)


def launch(a):
    if a not in (0, 1):
        raise ValueError("expected one address bit")
    return 0x224890E5 | (a << 20)


def edge(t):
    return 0x6C3996 >> (2*((t+11) % 12)) & 3


def frame(pair, t):
    return evolve(initial(pair) | (launch(0) << WIDTH), t % 12) % (1 << WIDTH)


def validate():
    """Exhaust the prefixes for arbitrary extensions of each crossing."""
    for a in (0, 1):
        for t in range(11):
            assert evolve(launch(a), t) & 3 == edge(t)
        assert evolve(launch(a), 11) & 1023 == TAGS[a]
    for pair in PAIRS:
        for t in range(12):
            z = frame(pair, t)
            assert z & 3 == edge(t)
            assert evolve(z | (edge(t) << WIDTH), 1) % (1 << WIDTH) == frame(pair, t+1)
    total = peak = 0
    for a, pair in product((0, 1), PAIRS):
        width = WIDTH+10
        states = {frame(pair, 11) | (TAGS[a] << WIDTH)}
        for t in range(TICKS):
            total += len(states)
            peak = max(peak, len(states))
            assert all(z & 3 == edge(t+11) for z in states)
            drop = 1 + (LOSS >> t & 1)
            keep = (1 << (width-drop))-1
            states = {evolve(z | (u << width), 1) & keep
                      for z in states for u in range(3-drop)}
            width -= drop
        assert width == 10 and states == {TAGS[int(pair[a])]}
    return total, peak


@lru_cache(maxsize=16)
def _stop(ticks):
    """Recover each old ray by a suffix XOR along the time coordinate."""
    a = sum((edge(t) & 1) << t for t in range(ticks))
    b = sum((edge(t) >> 1) << t for t in range(ticks))
    mask = (1 << ticks)-1
    start = []
    for i in range(364+5*ticks):
        datum = i <= 360 or i == 363 or (i >= 364 and i % 2 == 0)
        z = a | b
        shift = 1
        while shift < ticks:
            z ^= z >> shift
            shift *= 2
        a, b = z ^ (mask if datum else 0), a
        start.append(str(a & 1))
    return "".join(reversed(start))


def row(a, pairs, *, stop=False):
    """Fixed periodic tails for either the continuing or the terminating version."""
    text = "".join(bits(initial(pair), WIDTH) for pair in reversed(pairs))
    text += bits(launch(a), 32)
    if stop:
        ticks = 11+TICKS*len(pairs)
        cap = _stop(ticks)
        return Row(cap+text, 1-ticks-len(cap), "10", "0")
    return Row(text, -WIDTH*len(pairs), bits(initial("10"), WIDTH)[::-1], "0")


def replay(a, pairs, *, stop=False, extra=192, backend="auto"):
    """Compare ordinary physical rows, including every tick of both detectors."""
    if extra < 0:
        raise ValueError("expected a nonnegative observation length")
    seed = row(a, pairs, stop=stop)
    j = -DISPLACEMENT*len(pairs)-10 if stop else 0
    program = list(pairs) if stop else list(pairs)+["10"]*(extra//TICKS)
    controls = [a]
    expected = {}
    for k in range(len(program)+1):
        t, site = 11+TICKS*k, j+11+DISPLACEMENT*k
        text = "".join(bits(frame(p, 11), WIDTH) for p in reversed(program[k:]))
        expected[t, site-len(text), len(text)+10] = text+bits(TAGS[a], 10)
        expected[t+1, site+8, 1] = str(a)
        for i in range(k, len(program)):
            base = site+1-WIDTH*(i-k)
            expected[t+1, base-79, 1] = program[i][0]
            expected[t+1, base-11, 1] = program[i][1]
        if k < len(program):
            a = int(program[k][a])
            controls.append(a)
    end = 11+TICKS*len(pairs)
    checks = [(t, -363, 374) for t in range(end+extra+1)] if stop else []
    windows = sorted(list(expected)+checks)
    engine, actual = orbits.sample(seed, windows, backend)
    reports = []
    for key, raw in zip(windows, actual):
        if key in expected:
            assert raw == expected[key], (key, raw[:100], expected[key][:100])
        elif raw in MARKERS:
            reports.append((key[0], MARKERS.index(raw)))
    assert reports == ([(end, a)] if stop else [])
    return engine, controls, reports


def _drive(active, address, distance):
    """First contact between the two possible address waves and one free ray."""
    if not 1 <= distance <= WIDTH:
        raise ValueError("invalid distance from the active marker")
    offset = WIDTH-distance
    assert active >> WIDTH & 1023 == TAGS[address]
    old = active ^ (address << (WIDTH+7))
    branch = (old, old ^ (1 << (WIDTH+7)))
    for t in range(2*TICKS):
        x, y = drives = tuple(z >> (offset+1) & 3 for z in branch)
        if (x ^ y) & 1 or bool(x) != bool(y):
            return t, drives
        branch = tuple(evolve(z, 1) for z in branch)
    raise AssertionError("address failed to reach the target")


def contact(period=12288, visits=4, *, backend="auto"):
    """Short direct check of a first changing ray for the empty program.

    Only the top of the first record is needed here. For sufficiently
    large periods the first changing ray is farther away. Lean proves
    the construction for all depths without simulating these times.
    """
    if not 1 <= period <= 2**20 or visits < 1:
        raise ValueError("expected a short positive period and at least one visit")
    x = (launch(0) << WIDTH) | initial("10")
    diff = x ^ evolve(x, period)
    distance = WIDTH+1-diff.bit_length()
    if not 1 <= distance <= WIDTH:
        raise ValueError("the first changed ray is outside the first record")
    offset, drives = _drive(evolve(x, 11), 0, distance)
    contact_tick = 11+offset
    z = evolve(x, contact_tick)
    for delay in range(period):
        nxt = evolve(z, 1)
        if z >> (WIDTH-distance+1) & 1 and not nxt >> (WIDTH-distance+1) & 1:
            break
        z = nxt
    else:
        raise AssertionError("no falling edge")
    times = [period*m + contact_tick for m in range(visits)]
    need = sorted({t+delta for t in times for delta in (0, 1, delay, delay+1, delay+2)})
    windows = [(t, t-distance-1, 4) for t in need]
    engine, actual = orbits.sample(row(0, []), windows, backend)
    seen = dict(zip(need, actual))
    history = []
    reload = None
    for t in times:
        before, after = seen[t], seen[t+1][:2]
        b, a, near, far = map(int, before)
        assert near + 2*far == drives[0]
        if history:
            assert history[-1][0][0] != a
        written = tuple(reversed(tuple(map(int, after))))
        assert written == (a ^ (near | far), b ^ (a | near))
        history.append(((a, b), written))
        old_b, old_a, high, _ = map(int, seen[t+delay])
        new_b, new_a, low, _ = map(int, seen[t+delay+1])
        assert high == 1 and low == 0
        assert (new_a, new_b) == (1-old_a, 1-old_b)
        assert int(seen[t+delay+2][0]) == new_a ^ new_b
        assert reload is None or old_a == reload
        reload = new_a
    return engine, -distance, contact_tick, drives, history


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", choices=PAIRS)
    parser.add_argument("--address", type=int, default=0)
    parser.add_argument("--stop", action="store_true")
    parser.add_argument("--contact", action="store_true")
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    if options.check:
        print("Prefixes and peak simultaneous states", *validate())
    if options.contact:
        engine, ray, t, drives, history = contact()
        print(engine, "ray", ray, "first contact", t, "drive codes", drives)
        for m, (ab, written) in enumerate(history):
            print(t+12288*m, ab, "->", written)
    if options.pairs or not (options.contact or options.check):
        engine, controls, hits = replay(options.address, options.pairs, stop=options.stop)
        print(engine, "addresses", *controls)
        if options.stop:
            print("Stationary detector", hits)


if __name__ == "__main__":
    main()
