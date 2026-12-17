"""Recover generated Lamp values from one sparse snapshot of an ordinary orbit."""

from argparse import ArgumentParser

from research.drum.east_lamp.drum_east_lamp import (COPY, compile_inputs, initial_pair, install, literal_program,
                            literal_replay, literal_sites)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def needed(values, a=1, b=1):
    """Choose literal inputs for a specified sequence of computed writes."""
    history = [a, b, *map(int, binary(values))]
    return "".join(str(z ^ (x & y)) for x, y, z in zip(history, history[1:], history[2:]))


def decode(snapshot, tick, waits=(), backend="auto", right="0"):
    """Read B, A and successive payload rays without knowing any initial bits."""
    if len(snapshot) < 3 or set(snapshot) - set("01") or tick < 0:
        raise ValueError("expected a tick and at least three binary samples")
    n = len(snapshot)-2
    if waits and len(waits) != n:
        raise ValueError("one pause count per payload bit")

    def recover(zero, site, observed):
        _, (mask,) = sample(zero, [(tick, site+tick, 1)], backend)
        return int(observed) ^ int(mask)

    b = recover(Row(initial_pair(0, 0), -12, right=right), 219, snapshot[0])
    a = recover(Row(initial_pair(0, b), -12, right=right), 209, snapshot[1])
    seed = initial_pair(a, b)
    lamps = [a, b]
    payload = []

    def next_bit(j, trial):
        # The source has index 11 in this trial. A zero and the common
        # eastern suffix suffice for the entire rightmost ray.
        site = -12-len(trial)+11
        zero = Row("0"+trial[12:]+seed, site, right=right)
        bit = recover(zero, site, snapshot[j+2])
        payload.append(str(bit))
        lamps.append(bit ^ (lamps[-2] & lamps[-1]))
        return bit

    compile_inputs(n, next_bit, waits, backend, "PQ")
    return "".join(payload), "".join(map(str, lamps))


def archive(data, a=1, b=1, tick=None, waits=(), backend="auto", right="0"):
    """Check an ordinary active replay, then read its simultaneous eastbound samples."""
    n = len(data)
    name, codes, raw, lamps, _ = literal_replay(data, a, b, waits, backend, right, archive=True)
    program = tuple(codes)+(COPY, COPY)
    pauses = tuple(waits)+(0, 0) if waits else ()
    row = install(a, b, len(program), right, program=program, waits=pauses, backend=backend)
    starts = list(literal_sites(n+2, pauses))
    cut = starts[-1]
    row = Row(row.data[cut-row.start:], cut, right=right)
    # Check physical generation and delivery on the shorter finite patch.
    checks = []
    for j, (site, code) in enumerate(zip(starts, codes)):
        t = 39*((-1-site)//57)+32+int(code.islower())
        checks.append(((t, site+t, 1), lamps[j+2]))
        block = (-1-starts[j+2])//57-110
        checks.append(((39*(block+15), -1-18*(block+15), 1), lamps[j+2]))
        checks.append(((39*(block+17)+8, -1-18*(block+17), 1), lamps[j+2]))
    windows, expected = zip(*sorted(checks))
    _, first = sample(row, windows, backend)
    if tuple(first) != expected:
        raise AssertionError(("finite support", first, expected))
    if tick is None:
        tick = 3596+8580*(n+1)+3900*sum(waits)
    windows = [(tick, x+tick, 1) for x in (219, 209, *literal_sites(n, waits))]
    _, bits = sample(row, windows, backend)
    snapshot = "".join(bits)
    recovered = decode(snapshot, tick, waits, backend, right)
    if recovered != (raw, lamps):
        raise AssertionError((snapshot, recovered, raw, lamps))
    return name, codes, tick, snapshot, *recovered


def diagnostic(data, a=1, b=1, waits=(), backend="auto", right="0"):
    """Flip the newest outgoing ray when the moving packet has been restored."""
    n = len(data)
    codes = literal_program(data, waits, backend, archive=True)
    program = codes + (COPY,)*4
    pauses = tuple(waits)+(0,)*4 if waits else ()
    row = install(a, b, len(program), right, program=program, waits=pauses, backend=backend)
    sites = (219, 209, *literal_sites(n, waits))
    phase = 75+220*n+100*sum(waits)
    edit = 39*phase
    site = sites[-1]+edit
    # The current 690-cell register and all four subsequent copies.
    states = [(39*k, -12-18*k, 690) for k in range(phase, phase+4*220+1, 220)]
    lamps = [(39*(k+17)+8, -1-18*(k+17), 1) for k in range(phase, phase+4*220, 220)]
    tick = states[-1][0]+11
    live = sorted(states+lamps)
    windows = live+[(tick, r+tick, 1) for r in sites]
    name, raw = sample(row, windows, backend)
    _, changed = sample(row, windows, backend, flip=(edit, site))
    if raw[:-1] != changed[:-1] or raw[-1] == changed[-1]:
        raise AssertionError("the last ray alone should differ among these observations")

    def read(values):
        return decode("".join(values[len(live):]), tick, waits, backend, right)

    original, altered = read(raw), read(changed)
    for x, y in zip(original, altered):
        if x[:-1] != y[:-1] or x[-1] == y[-1]:
            raise AssertionError(("readout", x, y))
    return name, (edit, site), tick, original, altered


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("--pair", choices=["00", "01", "10", "11"], default="11")
    parser.add_argument("--tick", type=int)
    parser.add_argument("--waits", nargs="+", type=int, default=())
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", action="store_true", help="flip the newest outgoing ray")
    args = parser.parse_args()
    if args.edit:
        if args.tick is not None:
            parser.error("the diagnostic uses a fixed readout delay")
        print("backend, edit time and site, read time, original archive, altered archive")
        print(diagnostic(args.data, *map(int, args.pair), args.waits, args.backend))
        raise SystemExit
    print("backend, inputs, tick, sparse samples, recovered payload, lamp trace")
    print(archive(args.data, *map(int, args.pair), args.tick, args.waits, args.backend))
