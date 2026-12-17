"""Autonomous search for the first occupied two-bit record in a list of three.

The launch uses six literal input cells. Each record is written as an
integer from zero through three with its high bit first. Optional one-cell
diagnostics run separately and test just the next controller return.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.motor.loop import motor_loop as loop
from research.general.orbits import orbits
from research.quick_library.steer_word import quick_library_steer_word as motor
from research.quick_library.steer_signal.quick_library_steer_signal import first


BASE = 0x800000000000000000000000000000000000000000002C900000011E2F3FFC98FCA200000010800000000000000000000000000000000000000000004AF0
BITS = (67, 87, 349, 374, 618, 743)
STEPS = (7, 44, 83)
GUARD = 2120


def boot(a, b, c, suffix=0):
    if any(p not in range(4) for p in (a, b, c)) or suffix < 0:
        raise ValueError("expected three two-bit records and a natural suffix")
    inputs = (bit for p in (a, b, c) for bit in (p >> 1, p & 1))
    return BASE + sum(bit << i for bit, i in zip(inputs, BITS)) + (suffix << GUARD)


@dataclass(frozen=True)
class Result:
    runner: str
    inputs: str
    visits: tuple
    resets: int
    pass_index: int
    turn: bool
    signal_tick: int | None


def replay(a, b, c, suffix=0, *, backend="auto"):
    """Replay each 11-tick pass through the decision, then sample site zero.

    The finite time limit bounds this numerical test. The Lean proof
    establishes infinite silence on every rejecting launch.
    """
    x = boot(a, b, c, suffix)
    raw = f"{a:02b}{b:02b}{c:02b}"
    records = (a, b, c)
    stop = next((i for i, p in enumerate(records) if p), 3)
    accept = stop < 3 and records[stop] != 3
    w = loop.load(x)
    expected = {(0, i+111, 1): bit for i, bit in zip(BITS, raw)}
    visits = []
    for k, p in zip(STEPS, records):
        t, j = 22*k, 19+2*k
        visits.append((t+15, j+90, t+29, j+101))
        expected[t+15, j+90, 1] = str(int(p != 0))
        expected[t+29, j+101, 1] = str(int(p in (1, 2)))
        if p:
            break
    resets = None
    head = motor.strip(-137, 137) + motor.bits(motor.CRUISE, 30)
    for n in range(182):
        j, t = 19+n, 11*n
        row = head + motor.bits(w, w.bit_length()+8)
        expected[t, j-137, len(row)] = row
        if n % 2 == 0 and resets is None and w & loop.MASK != loop.FRAME:
            resets = n//2-1
        hit = motor.trigger(w)
        expected[t+11, j+27, 1] = str(int(hit))
        if hit or w % 4 == 2:
            break
        w = motor.advance(w)
    else:
        raise AssertionError("neither a turn nor the invariant escape")
    assert hit == accept
    assert n == ((27, 103, 181)[stop] if hit else (26, 100, 181, 181)[stop])
    assert resets == (7, 44, 83, 85)[stop]
    column = [(t, 0, 1) for t in range(3121)]
    windows = sorted(set(expected) | set(column))
    runner, cells = orbits.sample(motor.seed(loop.load(x)), windows, backend)
    seen = dict(zip(windows, cells))
    for key, text in expected.items():
        assert seen[key] == text, (key, text, seen[key])
    alarm = first("".join(seen[p] for p in column))
    assert (alarm is not None) == accept
    return Result(runner, raw, tuple(visits), resets, n, hit, alarm)


def diagnostic(a, b, c, stage, suffix=0, *, backend="auto"):
    """Flip only the OR site during a reached stage. Check seven ticks later."""
    x = boot(a, b, c, suffix)
    records = (a, b, c)
    if stage not in range(3) or any(records[:stage]):
        raise ValueError("stage must be reached")
    k = STEPS[stage]
    j, t = 19+2*k, 22*k
    edit = (t+15, j+90)
    windows = [(*edit, 1), (t+22, j+2, 92)]
    _, (cell, block) = orbits.sample(motor.seed(loop.load(x)), windows, backend, flip=edit)
    assert int(cell) == bool(records[stage])
    restored = block == motor.bits(motor.CRUISE, 30) + motor.bits(loop.FRAME, 62)
    assert restored == bool(records[stage])
    return restored


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--diagnostics", action="store_true")
    args = parser.parse_args()
    for row in product(range(4), repeat=3):
        result = replay(*row, args.suffix)
        print(result)
        if args.diagnostics:
            print("Separate one-cell edits restore the frame",
                  [diagnostic(*row, i, args.suffix) for i in range(len(result.visits))])
