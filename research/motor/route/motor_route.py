"""A stored address chooses between two literal data cells on the growing word.

The launch is an ordinary Rule 30 row. Both optional diagnostic changes
are separate experiments. Neither change is used to make a decision.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits import orbits
from research.motor.loop import motor_loop as loop
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer_signal.quick_library_steer_signal import first


BASE = 0x57EE79AF357C02A2191075D7D967C829111632BCDFA39
BITS = (59, 61, 81, 110)
STORED = (88, 150)
ADDRESS = (176, 128)


def payload(a, b, x, y, suffix=0):
    """A, B are the address inputs. X, Y are the two data candidates."""
    raw = a, b, x, y
    if any(v not in (0, 1) for v in raw) or suffix < 0:
        raise ValueError("expected four bits and a natural suffix")
    return BASE + sum(v << i for v, i in zip(raw, BITS)) + (suffix << 420)


@dataclass(frozen=True)
class Result:
    runner: str
    inputs: str
    stored: int
    address: int
    resets: int
    decision_tick: int
    decision_bit: int
    signal_tick: int | None
    edit: tuple | None


def replay(a, b, x, y, suffix=0, *, edit=None, backend="auto"):
    """Check all the registers up to the decision and site zero through 830.

    An absent match in this finite replay has a separate proof of silence
    in Lean. The optional edit flips just the saved NAND after tick 88.
    """
    if edit not in (None, STORED):
        raise ValueError("the only supported edit is (88, 150)")
    initial = payload(a, b, x, y, suffix)
    w = loop.load(initial)
    samples = {}
    returns = []
    for n in range(36):
        t, j = 11*n, 19+n
        # The runner samples each row before any diagnostic flip.
        raw = (motor.strip(-137, 137) + motor.bits(motor.CRUISE, 30)
               + motor.bits(w, w.bit_length()+8))
        samples[t, j-137, len(raw)] = raw
        if n % 2 == 0:
            returns.append(w & loop.MASK == loop.FRAME)
        if edit and t == edit[0]:
            w ^= 1 << (edit[1] - j - 30)
        hit = motor.trigger(w)
        samples[t+11, j+27, 1] = str(int(hit))
        if hit or w % 4 == 2:
            break
        w = motor.advance(w)
    else:
        raise AssertionError("neither a turn nor the invariant escape")

    taps = [(0, 111+i, 1) for i in BITS]
    taps.extend([(11, 179, 1), (*STORED, 1), (*ADDRESS, 1),
                 (176, 353, 1), (176, 351, 1)])
    column = [(t, 0, 1) for t in range(831)]
    windows = sorted(set(samples) | set(taps) | set(column))
    runner, cells = orbits.sample(motor.seed(loop.load(initial)), windows,
                                  backend, flip=edit)
    seen = dict(zip(windows, cells))
    for p, text in samples.items():
        assert seen[p] == text, (p, seen[p], text)
    assert [int(seen[p]) for p in taps[:4]] == [a, b, x, y]
    stored = int(seen[(*STORED, 1)])
    address = int(seen[(*ADDRESS, 1)])
    assert int(seen[11, 179, 1]) == stored == 1-(a & b)
    assert address == ((a & b) ^ (edit is not None))
    assert int(seen[176, 353, 1]) == x and int(seen[176, 351, 1]) == y
    resets = returns.index(False)-1
    assert resets == 8+2*address
    result = (y if a & b else x) if edit is None else 0
    assert n == (35 if a & b and edit is None else 31)
    assert hit == result
    # No timing or tape information enters this detector.
    alarm = first("".join(seen[p] for p in column))
    assert (alarm is not None) == bool(result)
    return Result(runner, f"{a}{b}{x}{y}", stored, address, resets,
                  11*(n+1), int(hit), alarm, edit)


def address_edit(a, b, x, y, suffix=0, *, backend="auto"):
    """Separate diagnostic at tick 176. Check only the next return."""
    row = motor.seed(loop.load(payload(a, b, x, y, suffix)))
    windows = [(*ADDRESS, 1), (198, 67, 62)]
    _, (address, frame) = orbits.sample(row, windows, backend, flip=ADDRESS)
    assert int(address) == (a & b)
    restored = frame == motor.bits(loop.FRAME, 62)
    assert restored == (not (a & b))
    return restored


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--diagnostics", action="store_true")
    args = parser.parse_args()
    for inputs in product((0, 1), repeat=4):
        print(replay(*inputs, args.suffix))
    if args.diagnostics:
        print("Separate one-cell changes")
        for inputs in product((0, 1), repeat=4):
            print(replay(*inputs, args.suffix, edit=STORED),
                  "Flip at 176 restores", address_edit(*inputs, args.suffix))
