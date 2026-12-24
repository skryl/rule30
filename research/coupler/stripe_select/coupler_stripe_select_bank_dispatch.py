"""Compile a desired word of first emissions and replay an unknown top input."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    PROGRAM, TAPS, Put, cross, field, seed,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_cascade import (
    follow, traces,
)


@dataclass(frozen=True)
class Plan:
    lower: tuple
    correction: int
    dates: tuple


def stream(load, low):
    """The exact incoming half-period at the next tap, indexed from load."""
    cols = cross.board()
    t = load
    for i, bit in enumerate(low):
        if cols[TAPS[i]] >> ((t-cross.BASE) % 16) & 1 != bit:
            t += 4 << i
    j = TAPS[len(low)]
    word = tuple(cols[j-2] >> ((t-cross.BASE+d) % 16) & 1 for d in range(4 << len(low)))
    if sum(word) % 2 != 1:
        raise AssertionError("no odd pulse count")
    return word


def predict(pulses, elapsed):
    """The first emission after elapsed and the accumulated tap change."""
    period = len(pulses)
    if elapsed < period:
        raise ValueError("allow one half-period for the first mode reset")
    # Discard whole periods only after keeping one reset in the scan.
    cycles = elapsed//period-1
    skipped = cycles*period
    mode, delta = 0, cycles % 2
    for t in range(skipped, elapsed+period+1):
        hit = t >= elapsed and mode
        pulse = pulses[t % period]
        delta ^= pulse
        mode = int(not mode and not pulse)
        if hit:
            return t+1, delta
    raise AssertionError("missed emission")


def schedule(load, elapsed, *, requested=None, preset=None):
    """Encode from commands or evaluate with an existing simultaneous preload."""
    if (requested is None) == (preset is None):
        raise ValueError("choose a desired word or one preload")
    word = requested if requested is not None else preset
    if len(word) != 2 or set(word)-{0, 1}:
        raise ValueError("two binary operands required")
    low, dates, signs = [], [], []
    for i, j in enumerate(TAPS):
        if i:
            elapsed = dates[-1]+2+(j-TAPS[i-1]-5)//2
        date, sign = predict(stream(load, low), elapsed)
        dates.append(date)
        signs.append(sign)
        if i < len(word):
            low.append(word[i] ^ sign if requested is not None else word[i])
    return Plan(tuple(low), signs[-1], tuple(dates)), tuple(signs)


@lru_cache(maxsize=8)
def step(word):
    """One fixed transition calculated with an unrelated reference load phase."""
    first, signs = schedule(3, 32, requested=word[:2])
    _, after = schedule(3, 36, preset=first.lower)
    return tuple(bit ^ a ^ b for bit, a, b in zip(word, signs, after, strict=True))


def compile_word(word):
    load = field(PROGRAM+(Put(1, 0, 0),), (0, 0))[1]
    elapsed = 31+(3-(load+31) % 4)
    plan, _ = schedule(load, elapsed, requested=word)
    code = PROGRAM+(Put(1, 0, plan.correction),)
    if field(code, plan.lower)[1] != load:
        raise AssertionError("input-dependent load time")
    return load, elapsed, plan, code


def replay(word=(1, 1), pin=1, backend="auto"):
    load, elapsed, plan, code = compile_word(word)
    x = seed(code, plan.lower, pin)
    other = seed(code, plan.lower, 1-pin)
    if x.data[:-2] != other.data[:-2] or x.data[-2:] != f"{pin}1":
        raise AssertionError("the program changed with its input")
    t = load+elapsed
    engine, data = traces(x, TAPS, 4, t, 17, backend)
    paths = []
    expected = word+(pin,)
    for k in range(17):
        trigger = t+4*k
        if data[trigger, 30][0] != 1 or any(data[trigger+d, 30][0] for d in range(1, 4)):
            raise AssertionError("clock")
        path = follow(data, TAPS, 4, trigger)
        if k % 8 == 0 and path.emissions != tuple(load+d+4*k for d in plan.dates):
            raise AssertionError(("input-dependent dates", path, plan))
        if path.commands != expected:
            raise AssertionError(("wrong transition", k, path, expected))
        paths.append(path)
        expected = step(expected)
    return engine, plan, tuple(paths)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="11")
    parser.add_argument("--pin", type=int, choices=(0, 1), default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    words = product(range(2), repeat=2) if args.all else [tuple(map(int, args.word))]
    for word in words:
        for pin in (0, 1) if args.all else (args.pin,):
            engine, plan, paths = replay(word, pin, args.backend)
            print(engine, plan, paths[0].commands, "->", paths[1].commands, paths[0].emissions)


if __name__ == "__main__":
    main()
