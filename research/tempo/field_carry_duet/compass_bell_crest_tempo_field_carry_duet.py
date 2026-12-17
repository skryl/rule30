"""Compare two serial populations on one recurrent Rule 30 tag reader."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_ping import compass_bell_crest_tempo_field_carry_ping as ping
from research.tempo.field_carry_choral.compass_bell_crest_tempo_field_carry_choral import PERIOD, STATION, chime, recur, supply
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import fields, source


def digits(word):
    """Separate counters. The serial encoder never compares the two totals."""
    for xs in fields(word):
        positive, negative = xs.count("1"), xs.count("0")
        for i in range(len(xs).bit_length()):
            yield (positive >> i) & 1, (negative >> i) & 1


def tape(pairs):
    return "".join(f"1001{x}{y}" for x, y in pairs)


def scan(column):
    """The Duet test, for every tick having all five raw samples in the past."""
    bits = int(binary(column)[::-1] or "0", 2)
    candidate = (bits << (4*PERIOD+793)) & (bits << (3*PERIOD+793))
    candidate &= ~(bits << (2*PERIOD+793))
    candidate &= bits ^ (bits << (2*PERIOD))
    return tuple(ping._dates(candidate & ((1 << len(column))-1)))


@dataclass(frozen=True)
class Result:
    backend: str
    sparse_mark: int | None
    chime_mark: int | None
    pairs: tuple
    selectors: str
    flips: tuple
    alarms: tuple
    onsets: tuple


def replay(word, *, extra=0, edit=None, backend="auto"):
    if extra < 0:
        raise ValueError("extra turns must be nonnegative")
    pairs = tuple(digits(word))
    controls = tape(pairs)
    count = len(controls)+1+extra
    data = supply(chime.menu(recur.literal(controls), count), backend)
    row = Row(data+"01", -len(data))
    live = chime.source(controls, count)
    steps = tuple(i+1 for i, a, b in live if a and b)
    mark = source(word).mark
    if bool(steps) != (mark is not None):
        raise AssertionError("the two raw tag interpreters disagree")
    flips = []
    if edit is not None:
        n, e, f = edit
        if not 0 <= n < len(pairs) or e not in (0, 1) or f not in (0, 1):
            raise ValueError("edit needs an existing digit and two Boolean switches")
        k = 6*n+5
        t = PERIOD*k+8614
        if e:
            flips.append((t, -8577))
        if f:
            d = 1 if live[k][1] else 3
            flips.append((t+d, -8581+d))
    windows = []
    for i in range(count):
        t = PERIOD*i+8614
        windows.extend([(t-8614, 0, 1), (t, -8577, 1), (t+1, -8580, 1), (t+3, -8578, 1)])
    mode, values = sample(row, windows, backend, flips=flips)
    selectors = ""
    current = 0
    joint = set()
    for i, (_, a, b) in enumerate(live):
        pin, first, high, low = values[4*i:4*i+4]
        if (int(pin) != current or int(first) != 1-current or int(high if current else low) != b
                or (not flips and a != current)):
            raise AssertionError(("bad physical contacts", i, current, a, b))
        selectors += pin
        if current and b:
            joint.add(PERIOD*i+9228)
        current ^= 1 ^ b
        if edit is not None and i == k:
            current ^= e ^ f
    end = PERIOD*(count-1)+9229
    _, samples = sample(row, ((t, STATION, 1) for t in range(end)), mode, flips=flips)
    column = "".join(samples)
    alarms = scan(column)
    onsets = ping.scan(column)[0]
    expected = {PERIOD*(6*i+5)+9228 for i, (x, y) in enumerate(pairs) if x != y}
    if edit is not None and e != f:
        expected ^= {PERIOD*k+9228}
    if alarms != tuple(sorted(expected)):
        raise AssertionError(("wrong Duet comparison", alarms, expected))
    if not flips:
        starts = tuple(t for t in sorted(joint) if t-PERIOD not in joint)
        if starts != onsets or bool(onsets) != (mark is not None):
            raise AssertionError(("wrong Ping decoder", onsets, starts))
    return Result(mode, mark, steps[0] if steps else None, pairs, selectors, tuple(flips), alarms, onsets)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--edit", type=int, nargs=3, metavar=("DIGIT", "FIRST", "SECOND"))
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, extra=args.extra, edit=args.edit, backend=args.backend))
