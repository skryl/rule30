"""Check three streams of the P=11 eight-rule program in one Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.relay.compass_bell_aperture_seven_sound_relay import (
    COLUMNS,
    geometry,
    patch,
)
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track.kiln.track_kiln import source
from research.track.signal.track_signal import table


# Relative (age, site) from the literal. Each point belongs to just one bank.
BANKS = (
    ((1, 0), (0, 0), (0, -17), (0, -15), (0, -14), (0, -12), (0, -10), (0, -9)),
    ((0, -7), (2, 1), (0, -6), (0, -4), (0, -3), (0, -2), (0, 1), (1, -17)),
    ((1, -12), (1, -3), (1, 1), (2, 0),
     (2, -10), (2, -9), (2, -8), (2, -7), (2, -6), (2, -5), (2, -4), (2, -3)),
    ((2, -15), (2, -14), (2, -13), (2, 2),
     (2, -12), (2, -1), (3, -9), (3, -8), (3, -7), (3, -6), (3, -5), (3, -4)),
    ((3, 2), (3, 0), (3, -14), (3, -13), (3, 1), (4, -11), (4, -10), (4, -8)),
)


def write(w):
    if len(binary(w)) % 4 != 1:
        raise ValueError("expected length 4m+1")
    return "".join(a+("1" if i % 4 == 2 else a) for i, a in enumerate(w))


def install(w, backend="auto"):
    """Fixed initial mark, paired literal data and one terminal high."""
    commands = write(w)+"1"
    rig = geometry(len(commands))
    data = f"{patch(1, commands, backend):0{rig.width}b}"[::-1]
    return Row(data, 1, "".join(str(x & 1) for x in COLUMNS)), rig


@dataclass(frozen=True)
class Trace:
    backend: str
    stream: str
    before: str
    after: str
    records: tuple[tuple[str, ...], ...]
    tapes: tuple[str, str, str]
    release: int
    change: tuple[int, int] | None
    horizon: int | None
    hit: int | None


def windows(rig):
    selected = rig.letters[4:-1:8]
    points = set(rig.letters)
    points.add((rig.release, rig.gate))
    for t, z in selected:
        points.update(((t, z+5), (t+6, z+1)))
        for bank in BANKS:
            points.update((t+d, z+j) for d, j in bank)
    return selected, sorted(points)


def verify_tapes(w, tapes, remove):
    """Compare with literal single-bit CTS commands only after reading the CA."""
    visits = list(source(w, 6, "11"))
    expected = [v[2] for v in visits[4:]]
    if remove:
        # Delete exactly the second 12-bit Y record. At epoch 5 the cursor is 0.
        if visits[5][1] != 0 or expected[1][:24] != "000100000000"*2:
            raise AssertionError("missing initial Y1 pair")
        expected[1] = expected[1][:12]+expected[1][24:]
        for _, successor in Program(table("11")).states(expected[1], len(expected[1])):
            pass
        expected[2] = successor
    if tapes != tuple(expected):
        raise AssertionError((w, remove, tapes, expected))


def replay(w, *, backend="auto", remove=False, alarm=False):
    """Sample the fixed contacts, optionally checking the full alarm cone."""
    if remove and not w.startswith("001"):
        raise ValueError("the single deletion experiment starts with 001")
    row, rig = install(w, backend)
    active, points = windows(rig)
    flip = (active[0][0]+2, active[0][1]+2) if remove else None
    name, bits = sample(row, [(t, z, 1) for t, z in points], backend, flip=flip)
    observed = dict(zip(points, bits, strict=True))
    if flip is not None:
        # The sampling API reads the old value on the altered tick.
        if observed[flip] != "1":
            raise AssertionError("expected a high extra copy")
        observed[flip] = "0"
    stream = "".join(observed[p] for p in rig.letters)
    if stream != write(w)+"1":
        raise AssertionError("literal input disturbed")
    before = "".join(observed[t, z+5] for t, z in active)
    after = "".join(observed[t+6, z+1] for t, z in active)
    records = tuple(tuple("".join(observed[t+d, z+j] for d, j in bank) for bank in BANKS)
                    for t, z in active)
    x = "".join(b for block in records for b in block[:2] if "1" in b)
    y = "".join(b for block in records for b in block[2:4] if "1" in b)
    result = "".join(b[4] for b in records if "1" in b[4])
    tapes = x, y, result
    verify_tapes(w, tapes, remove)
    phase = 0
    for i, block in enumerate(records):
        if int(before[i]) != phase:
            raise AssertionError(("incoming phase", i))
        phase ^= sum("1" in bank for bank in block[2:4]) % 2
        if int(after[i]) != phase:
            raise AssertionError(("outgoing phase", i))
    release = int(observed[rig.release, rig.gate])
    if release != 1-phase:
        raise AssertionError("unexpected terminal signal")
    horizon = hit = None
    if alarm:
        horizon = rig.error
        _, hit = first(row, "0010", horizon, backend, site=-3, flip=flip)
        if hit != (horizon if release else None):
            raise AssertionError(("stationary alarm", hit, horizon, release))
    return Trace(name, stream, before, after, records, tapes, release, flip, horizon, hit)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("word")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--alarm", action="store_true", help="scan sites -3 to 0 from tick zero")
    ap.add_argument("--remove", action="store_true", help="reset the first optional Y1 only")
    args = ap.parse_args()
    trace = replay(args.word, backend=args.backend, remove=args.remove, alarm=args.alarm)
    print(trace.backend, f"diagnostic flip {trace.change}" if trace.change else "ordinary run")
    print("literal stream", trace.stream)
    print("incoming", trace.before, "outgoing", trace.after, "release", trace.release)
    print("t             z      X1       X2       Y1           Y2           retained")
    for (t, z), block in zip(geometry(len(trace.stream)).letters[4:-1:8], trace.records, strict=True):
        print(f"{t:<10} {z:8}", *block)
    print("epoch 4, 5, 6 lengths", *(len(t) for t in trace.tapes))
    if args.alarm:
        print("first 0010 through", trace.horizon, "=", trace.hit)
