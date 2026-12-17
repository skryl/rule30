"""Replace a generated one by a complete zero command at tick 98.

Materialize the exact finite patch for the short-input branch. Both
trajectories share every initial cell. Only the diagnostic trajectory
changes site 169 after the first move.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch.forward_loom_switch import plate, west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

LEFT = 8-143*109
WIDTH = 81-LEFT


@lru_cache(maxsize=1)
def lower():
    return west(483, 8-483-LEFT) + plate(20-483, 483)


def encode(word):
    if len(binary(word)) > 1:
        raise ValueError("this layout accepts zero or one input symbol")
    high = evolve(0x3B1, 2*launch(0, word))
    payload = (high << 63) + 0x1C3F7353C1CDCCA4
    return Row(lower()+f"{payload:073b}"[::-1], LEFT, plate(20-143, 143)[::-1])


def replay(word="1", *, edit=False, backend="auto"):
    if edit and word != "1":
        raise ValueError("the generated-head diagnostic requires input 1")
    x = encode(word)
    windows = [(i, -2, 4) for i in range(1025)]
    checks = [(0, 57, 24), (1, 81, 1), (483, 8, 10)]
    if word == "1":
        checks += [(t, 57+t, 24) for t in (4, 32, 66, 98, 146 if edit else 114)]
        if not edit:
            checks.append((1024, 57+1024, 24))
    windows = sorted(windows+checks)
    mode, cells = sample(x, windows, backend, flip=(98, 169) if edit else None)
    values = dict(zip(windows, cells, strict=True))
    if len(x.data) != WIDTH or values[1, 81, 1] != "1":
        raise AssertionError("width or raw program")
    if word == "1":
        def frame(t):
            return int(values[t, 57+t, 24][::-1], 2)

        y = frame(0)
        if (y != 0xF50E1F or (y ^ frame(4)) >> 19 != 1 or
                (y ^ frame(32)) >> 14 != 1 or (not edit and y ^ frame(1024) != 1)):
            raise AssertionError("incorrect taps")
        # sample() reports the pre-intervention value at the flip tick.
        if frame(98) ^ frame(66) != 1 << 14:
            raise AssertionError("the complete replacement band must differ at tap four only")
        head = "0" if edit else "1"
        stamp = 2*(launch(3, head)-launch(0, "1"))
        if frame(98) ^ (int(edit) << 14) != evolve(y, stamp):
            raise AssertionError("wrong generated tape")
        end = 98+2*(launch(6, "")-launch(3, head))
        if frame(end) != evolve(y, 114):
            raise AssertionError("missing final empty parse")
    else:
        head = end = None
    packet = int(values[483, 8, 10][::-1], 2)
    first = next((t for t in range(1025) if values[t, -2, 4] == "0011"), None)
    expected = (49, 499) if head == "1" else (429, None)
    if (packet, first) != expected:
        raise AssertionError((packet, first, expected))
    return mode, head, end, packet, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, backend=args.backend))
