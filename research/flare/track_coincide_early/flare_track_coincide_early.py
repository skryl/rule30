"""Nineteen powers an unbounded family with a finite two-bit physical image.

The raw cyclic tag and Rule 30 computations are evaluated independently.
This replay tests matching pin traces, with no claim of a wire from the
moving command source. The Lean proof covers the infinite suffix.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.double_relay_bobbin_track.stride.double_relay_bobbin_track_stride import date
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.track_coincide.flare_track_coincide import install
from research.general.orbits.orbits import sample


PAYLOAD = "1"*19


def fields(word):
    """Only three frame bits are fixed. Only a and b enter the receiver."""
    q, r = divmod(len(word), 9)
    if r or not q or q & (q-1) or any(c not in "01" for c in word) or word[::4*q] != "000":
        raise ValueError("expected 9 times a power of two bits, with three framing zeros")
    return int(word[2*q]), int(word[6*q])


def patch(word):
    a, b = fields(word)
    return 0x3827E7 | (1-a) << 16 | (1-b) << 14


@dataclass(frozen=True)
class Reading:
    patch: str
    startup: str
    tests: str
    first_request: int
    empty: int | None
    first_00_end: int | None
    backend: str


def run(word, tests=32, shift=0, *, backend="auto"):
    if tests < 1 or shift < 0:
        raise ValueError("positive number of requests and nonnegative shift required")
    seed = patch(word)
    row = install(seed, shift)
    end = 11*(3+tests)+248+286*shift
    windows = [(t, 1, 2) for t in range(end+1)]
    windows += [(11*i+t, row.start+offset, 1)
                for i in range(4+tests) for t, offset in ((0, 6), (1, 6), (3, 4))]
    windows.sort()
    name, readings = sample(row, windows, backend)
    trace = "".join(s[-1] for s in readings if len(s) == 2)
    pins = [int(s) for s in readings if len(s) == 1]
    codes = "".join(str(a+2*b+4*(1-c)) for a, b, c in zip(pins[::3], pins[1::3], pins[2::3]))
    if "7" in codes:
        codes = codes[:codes.index("7")+1]
    if "7" in codes[:4]:
        raise AssertionError("startup release")
    first = date(len(PAYLOAD), len(word), 0)
    src = replay(PAYLOAD, word, first+144*(len(codes)-5)+31)
    highs = set(src.highs)
    for i, c in enumerate(codes[4:]):
        j = first+144*i
        expected = (j+10 in highs) + 2*(j in highs) + 4*(j+20 in highs)
        if int(c) != expected:
            raise AssertionError(("wrong delivery", i, c, expected))
    alarm = first_end(trace, "00")
    if "7" in codes:
        if alarm != 292+286*shift or first_break(trace[:alarm+1]) != alarm:
            raise AssertionError("wrong first break")
        if src.empty != 40*len(word):
            raise AssertionError("wrong exhaustion date")
    elif alarm is not None or src.empty is not None or first_break(trace) is not None:
        raise AssertionError("unexpected report")
    return Reading(hex(seed), codes[:4], codes[4:], first, src.empty, alarm, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="000000100")
    p.add_argument("--tests", type=int, default=32)
    p.add_argument("--shift", type=int, default=0)
    args = p.parse_args()
    print(run(args.word, args.tests, args.shift))
