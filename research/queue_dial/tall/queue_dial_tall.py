"""Check the 71-cell moving guard on the common orbit of eight launch paths."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.queue_dial.tri.queue_dial_tri import MASKS, source
from research.general.rule30.rule30 import Row
from research.watch_head_canal.needle.watch_head_canal_needle import age


SEED = 0x6BE71EC8A7751764B8
PERIOD = 1 << 26
STROBE = 112
PINS = (13, 19, 30)
IGNORE = sum(1 << i for i in PINS)
WORDS = (
    0x6BEDEBDCBA18FE2C3C, 0x6BEDEBDCBA74D86A3F, 0x6BEDEBDCBA18F1B88B,
    0x6BEDEBDCBA74D7B884, 0x6BEDEBDCBA18FE19C8, 0x6BEDEBDCBA74D852EA,
    0x6BEDEBDCBA18F1997A, 0x6BEDEBDCBA74D78732,
)
GUARD = {w & ~IGNORE: mask for mask, w in zip(MASKS, WORDS, strict=True)}


def start(mask):
    return STROBE*(age(0, source(mask).tape)-733)


def launch(mask):
    return STROBE*(age(8, source(mask).generated)-733)


def result(z):
    """The alarm needs only membership in the guard and the three raw cells."""
    if z & ~IGNORE not in GUARD:
        return False
    a, b, c = (z >> i & 1 for i in PINS)
    return c >= a+b


def votes(z):
    return "".join(str((z >> i & 1) ^ int(j != 2)) for j, i in enumerate(PINS))


def replay(backend="auto", ticks=512):
    """Native light-cone samples on the 71-cell ray, starting from its certified top."""
    if ticks < 1:
        raise ValueError("positive tick count required")
    x = Row(f"{SEED:071b}"[::-1], 0)
    name, readings = sample(x, [(t, t, 71) for t in range(ticks)], backend)
    z = SEED
    for t, word in enumerate(readings):
        if int(word[::-1], 2) != z:
            raise AssertionError(("ray", t))
        z ^= z >> 1 | z >> 2
    return name


def scan():
    """Exhaust one full ordinary period by direct packed stepping."""
    z = SEED
    out = []
    care = ((1 << 71)-1) ^ IGNORE
    for t in range(PERIOD):
        if z & care in GUARD:
            label = GUARD[z & care]
            if label != votes(z) or t != launch(label) or z != WORDS[int(label, 2)]:
                raise AssertionError(("unexpected label", t, label))
            if result(z) != (source(label).halt is not None):
                raise AssertionError(("wrong output", t, label))
            out.append((t, label, result(z)))
        z ^= z >> 1 | z >> 2
    if z != SEED or sorted(m for _, m, _ in out) != list(MASKS):
        raise AssertionError("wrong period or missing event")
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="step all 67,108,864 ticks")
    args = parser.parse_args()
    print(f"{replay(args.backend)} agrees on the initial moving strip")
    if args.full:
        for tick, mask, alarm in scan():
            print(tick, mask, int(alarm))
