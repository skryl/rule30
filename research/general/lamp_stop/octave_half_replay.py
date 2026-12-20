"""Replay the three physical fronts and arithmetic using a single weighted source."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.octave_half import CODE, SEED, effective, receiver
from research.general.lamp_stop.octave_half_gate import stage
from research.general.lamp_stop.octave_half_triad import profiles, receiver as third
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.track.spool import quotient_pace as pace


def extend(v, n):
    weight = 99*(2759+6467*(len(v)+1+n)+4613*sum(w for w, _ in v)) % 272
    return [*v, (weight, True), *([(0, False)]*n)]


def encode(v):
    """Optimize only fixed blank padding. Never choose it by the operand bits."""
    if not v:
        raise ValueError("expected at least one operand")
    return min((extend(v, n) for n in range(68)), key=pace.age)


def install(v):
    code = encode(v)
    if pace.age(code) % 4 or pace.padding(code):
        raise AssertionError("misaligned external clock")
    word = (pace.signal(code) << 176) | (SEED << 12) | (28 << 7) | 101
    size = 176+1194+pace.width(code)+2521
    return Row(f"{word:0{size}b}"[::-1], -176)


@dataclass(frozen=True)
class Trace:
    engine: str
    input_tick: int
    onsets: tuple[int, int, int]
    parity: int
    digits: tuple[int, int, int]
    half_sum: int
    carry_bar: int
    nand: int
    majority: int
    raw_edge: int


def replay(v, *, flip=None, backend="auto"):
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for weighted replay")
    if flip not in (None, "carry", "internal"):
        raise ValueError("expected carry or internal")
    x, code = install(v), encode(v)
    # Probe every possible first pulse tick around each predicted source clock.
    # The warm-up of the whole receiver is checked for all durations in Lean.
    a = pace.arrival(code)
    probes = [(a, a, 49)]
    regions = ((-164, 14, receiver()[1]), (-169, 14, stage(True)[1]), (-176, 15, third()[1]))
    for i, width, _ in regions:
        probes.extend((s, i+s, width) for s in range(a, a+170))
    tick = pace.contact(code)
    reads = [(tick+10, tick+10-176, 11), (tick+13, tick+13-176, 1),
             (tick+14, tick+14-174, 1)]
    change = None if flip is None else (tick+10, tick+10-176+(7 if flip == "carry" else 4))
    windows = sorted(probes+reads)
    engine, values = sample(x, windows, backend, flip=change)
    data = dict(zip(windows, (int(z[::-1], 2) for z in values), strict=True))
    if data[a, a, 49] != CODE["high"][1]:
        raise AssertionError("bad input pulse")
    starts, words = [], []
    for i, width, clock in regions:
        for s in range(a, a+170):
            word = data[s, i+s, width]
            if effective(word) != clock[s % len(clock)]:
                starts.append(s)
                words.append(word)
                break
        else:
            raise AssertionError(("no departure", i))
    pins, nand, majority = (data[x] for x in reads)
    digits = tuple((pins >> i) & 1 for i in (6, 9, 0))
    p = (words[0] >> 8) & 1
    half_sum, carry_bar = (pins >> 10) & 1, (pins >> 7) & 1
    low, middle, high = digits
    if p != low or words[0] != 0x2690 + 256*p:
        raise AssertionError("bad remainder handoff")
    if digits != tuple(pace.delay(code) >> i & 1 for i in range(3)):
        raise AssertionError("bad quotient digits")
    if (half_sum, carry_bar) != (low ^ middle, 1-(low & middle)):
        raise AssertionError("bad half-adder")
    expected = int(sum(digits) >= 2)
    expected_nand = 1-(low & middle & high)
    if flip == "carry":
        expected = high & (low | (1-middle))
    if flip == "internal":
        expected = low ^ (middle | high)
        expected_nand = (1-high) | middle
    if (nand, majority) != (expected_nand, expected):
        raise AssertionError(("wrong operation", digits, nand, majority))
    if starts[0] != tick or starts[1] != tick+(9+low if middle else 4):
        raise AssertionError(("handoff", starts))
    if flip is None:
        i = pace.delay(code) % 8
        _, _, _, _, lag, size, goal, *_ = list(profiles())[i]
        if starts[2] != starts[1]+lag or words[2] % (1 << size) != goal:
            raise AssertionError(("final pulse", starts, words[2]))
    return Trace(engine, a, tuple(starts), p, digits, half_sum, carry_bar, nand, majority, words[2])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="low bit first")
    parser.add_argument("--flip", choices=("carry", "internal"))
    args = parser.parse_args()
    print(replay(pace.dense(args.bits), flip=args.flip))
