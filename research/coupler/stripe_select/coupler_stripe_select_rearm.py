"""Forward replay of a finite write program followed by a six-tick receiver."""

from argparse import ArgumentParser
from functools import lru_cache

from research.coupler.stripe_select.coupler_stripe_select import block, word
from research.coupler.stripe_select.coupler_stripe_select_code import inverse, prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


BASE = (0x365716A7A, 0x8D95C5A9E)
PATCH = (0x7A5DA76F2C9752077A365716A7A36571, 0x7A482099A8B4D86F8FF2381B419F995C)
TAG = (0x7A5DA, 0x7A482)


def background(mode, start, stop):
    return "".join(str(BASE[mode] >> (j % 36) & 1) for j in range(start, stop))


def instructions(records):
    return [(64, *r) for r in records] + [(64*(9-len(records) % 9), 0, 1, 1)]


@lru_cache(maxsize=16)
def compile_field(records, mode):
    """Prepare the whole passive field before choosing either starting address."""
    if mode not in (0, 1):
        raise ValueError("binary mode required")
    tape = prepare(instructions(records))
    ticks = len(tape)//2
    bits = int(tape[::-1], 2)
    target = bits
    for _ in range(ticks):
        target ^= (target >> 1) | (target >> 2)
    # Include an extra 36 cells to check the exterior phase at the cut.
    west = 128 + 13*ticks + 36
    end = background(mode, -west, -128) + word(PATCH[mode], 128)
    goal = int(end[::-1], 2) | (target << west)
    raw = inverse(goal, west+len(tape), ticks)
    if raw >> west != bits:
        raise AssertionError("changed the input code")
    start = -west-len(tape)
    patch = word(raw, -start)
    if patch[:36] != background(mode, start, start+36):
        raise AssertionError("wrong exterior phase")
    return ticks, patch[36:], background(mode, start, start+36)[::-1]


def seed(records, mode, b):
    if b not in (0, 1):
        raise ValueError("binary starting address required")
    ticks, patch, left = compile_field(tuple(records), mode)
    return ticks, Row(patch+str(int(b))+"1", start=-len(patch), left=left)


def replay(records, mode, b, repeats=12, backend="auto"):
    if repeats < 1:
        raise ValueError("check at least one return")
    ticks, x = seed(records, mode, b)
    # Sample the actual finite receiver at the start of each instruction and
    # the fixed west-moving station every tick. No changes during evolution.
    steps = instructions(records)
    end = ticks + 6*repeats
    windows = [(t, -20-t, 27) for t in range(end+1)]
    t = 0
    for d, *_ in steps:
        windows.append((t, -t-2*d, 11))
        t += d
    windows.append((end, -end-128, 128))
    windows.sort()
    engine, values = sample(x, windows, backend)
    frames = [raw for (_, _, w), raw in zip(windows, values) if w == 27]
    loaded = [raw for (_, _, w), raw in zip(windows, values) if w == 11]
    if values[windows.index((end, -end-128, 128))] != word(PATCH[mode], 128):
        raise AssertionError("terminal wall not restored")
    t = 0
    for (d, p, q, new), raw in zip(steps, loaded):
        if raw != word(block((p, q), new), 11) or frames[t][20:22] != f"{b}1":
            raise AssertionError(("lost finite record or address", t))
        t += d
        a, c = p^b, q^(1-b)
        b = (p if b else q)^new
        if frames[t][20:] != f"{b}1{a}{a}0{c}{c}":
            raise AssertionError(("wrong transfer", t))
    marker = word(TAG[mode], 20)
    visits = [t for t, frame in enumerate(frames) if frame.startswith(marker)]
    if visits != list(range(ticks, end+1, 6)):
        raise AssertionError(("marker schedule", visits))
    addresses = []
    for t in visits:
        raw = frames[t]
        if raw[20:22] != f"{b}1" or (raw[10], raw[14]) != ("1", "0"):
            raise AssertionError(("bad rearm", t))
        addresses.append(int(raw[20]))
        if t < end:
            u = 1-b
            b ^= mode
            if frames[t+6][20:] != f"{b}1{u}{u}0{u}{u}":
                raise AssertionError(("wrong terminal write", t))
    return engine, ticks, tuple(addresses)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="*", default=["101", "010", "101"])
    parser.add_argument("--address", type=int, choices=(0, 1), default=1)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--repeats", type=int, default=12)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    records = [tuple(map(int, bits)) for bits in args.records]
    if any(len(r) != 3 for r in records):
        parser.error("records must be binary triples P,Q,F")
    engine, ticks, addresses = replay(records, int(args.alternate), args.address,
                                      args.repeats, args.backend)
    print(f"{engine}  first marker {ticks}  addresses {''.join(map(str, addresses))}")


if __name__ == "__main__":
    main()
