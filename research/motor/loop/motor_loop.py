"""Two passes of the moving reader. The initial word is the only input.

The optional one-cell edits are diagnostic controls. The unedited run
samples the input, both copies of NAND, the new memory cell, the next
frame and both fixed alarm sites on the same ordinary Rule 30 orbit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer.quick_library_steer import bits, strip


FRAME = 0x3810BFC4E70FDFFC
MASK = (1 << 62) - 1
BASE = 0x715A24
SYMBOLS = (0x05, 0x35, 0x5D, 0x65, 0x85, 0x9D, 0xB5)


def load(x):
    if x < 0:
        raise ValueError("payload must be a natural number")
    return FRAME | (x << 62)


def arguments(a, b, suffix=0):
    if a not in (0, 1) or b not in (0, 1) or suffix < 0:
        raise ValueError("expected two bits and a natural suffix")
    return BASE | a | (b << 1) | (suffix << 36)


def symbol(x):
    return (motor.advance(load(x)) >> 54) & 255


def enabled(x):
    return symbol(x) in (0x05, 0x35)


def payload(x):
    """The shifted high part, even for a round that loses the frame."""
    if x < 0:
        raise ValueError("payload must be a natural number")
    y = (FRAME >> 42) | (x << 20)
    for _ in range(22):
        y ^= (y >> 1) | (y >> 2)
    return y


def previous(y):
    """External inverse on the image. It never acts on a running row."""
    if y < 0:
        raise ValueError("expected a natural number")
    for _ in range(22):
        z = 0
        for i in range(y.bit_length()-1, -1, -1):
            z = (z << 1) | (((y >> i) & 1) ^ bool(z & 3))
        y = z
    if y & ((1 << 20)-1) != FRAME >> 42:
        raise ValueError("word is outside the image")
    return y >> 20


def trace(x, limit):
    """Yield the incoming payload and the computed byte, including first exit."""
    if limit < 1:
        raise ValueError("expected a positive number of attempts")
    for _ in range(limit):
        q = symbol(x)
        yield x, q
        if q not in (0x05, 0x35):
            return
        x = payload(x)


@dataclass(frozen=True)
class Result:
    runner: str
    inputs: str
    nand: int
    stored: int
    second_reset: bool
    first_report: int | None
    edit: tuple | None


def replay(a, b, suffix=0, *, edit=None, backend="auto"):
    """Check 44 ticks and sample the monitor through tick 351.

    None means no hit in that observation interval. The separate Lean
    proof settles the infinite negative cases for suffix zero.
    """
    if edit not in (None, (11, 109), (22, 113)):
        raise ValueError("edit must be None, (11, 109) or (22, 113)")
    x = arguments(a, b, suffix)
    w = load(x)
    start = motor.seed(w)
    windows = [(t, i, 1) for t in range(352) for i in (-137, 0)]
    expected = {}
    # Every input enables two passes. Even a miss on the second attempt
    # still leaves both passes of that attempt in the eastbound mode.
    for n in range(5):
        j, t = 19+n, 11*n
        raw = strip(-137, 137)+bits(motor.CRUISE, 30)+bits(w, w.bit_length()+8)
        expected[t, j-137, len(raw)] = raw
        if n == 4:
            break
        if edit and edit[0] == t:
            w ^= 1 << (edit[1]-j-30)
        assert not motor.trigger(w)
        w = motor.advance(w)
    windows += [(0, 111, 2), (11, 108, 2), (22, 113, 1), (44, 53, 62)]
    windows += list(expected)
    windows.sort()
    runner, words = orbits.sample(start, windows, backend, flip=edit)
    seen = dict(zip(windows, words))
    for key, text in expected.items():
        assert seen[key] == text, (key, text, seen[key])
    nand = 1-(a & b)
    assert seen[0, 111, 2] == f"{a}{b}"
    assert seen[11, 108, 2] == str(nand)*2
    value = int(seen[22, 113, 1])
    reset = seen[44, 53, 62] == bits(FRAME, 62)
    assert value == (a & (nand ^ (edit == (11, 109))))
    if edit != (11, 109) or (a, b) == (1, 0):
        assert reset == (not (value ^ (edit == (22, 113))))
    hit = next((t for t in range(352) if seen[t, -137, 1] != seen[t, 0, 1]), None)
    return Result(runner, seen[0, 111, 2], nand, value, reset, hit, edit)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostics", action="store_true")
    opts = parser.parse_args()
    for a, b in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        print(replay(a, b, opts.suffix, backend=opts.backend))
    if opts.diagnostics:
        for edit in [(11, 109), (22, 113)]:
            print(replay(1, 0, opts.suffix, edit=edit, backend=opts.backend))


if __name__ == "__main__":
    main()
