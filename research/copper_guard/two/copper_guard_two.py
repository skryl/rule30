"""Source replay and common-date search on the original two-rule Queue.

The C++ replay covers exactly one period of the retained moving strip.
It does not simulate the stationary sender. Lean proves its all-time behavior.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import check_output

from research.compass_queue.overview.compass_queue import Board, Program, Row, evolve, header, launch
from research.compass_queue.mask.compass_queue_mask import tape, words
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import binary


PROGRAM = Program(("11", "00"))
BOARD = Board(0, header(PROGRAM))


@dataclass(frozen=True)
class Scan:
    original: str
    output: str
    base: int
    arrival: int
    read: int


def scan(bits, mask="1"):
    """Execute exactly enough commands to consume every initial cell."""
    if "1" not in binary(mask) or not binary(bits):
        raise ValueError("need a positive width and a nonzero mask")
    word = tape(bits, mask)
    initial = "".join(b+"0" for b in word)+"01"
    j = 3*len(initial)
    start = launch(0, initial)
    states = list(PROGRAM.states(initial, len(initial)))
    if len(states) != len(initial)+1:
        raise AssertionError("early drain")
    phase, output = states[-1]
    if (phase, output) != (0, "11"*word.count("1")+"00"):
        raise AssertionError("incomplete generation")
    arrival = launch(j, output)-start
    return Scan(initial, output, start, arrival, arrival+(1 << j))


def strip(width, binary_path):
    """Read the stroboscopic raw tap through one complete period."""
    text = check_output([Path(binary_path).resolve(), str(width)], text=True)
    distance, clocks = text.splitlines()
    k = 6*width+7
    if len(binary(clocks)) != 2 << k or not 1 <= int(distance) <= 116:
        raise ValueError("unexpected native replay")
    return -int(distance), clocks


def verify(ray, clocks, backend):
    """Independently sample the first 128 strobes using orbit_fast."""
    ticks = [BOARD.P*i+1 for i in range(128)]
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        x = evolve(int(BOARD.header[::-1], 2) << -ray, 1)
        mode, results = "python", []
        for _ in ticks:
            results.append(str(x & 1))
            x = evolve(x, BOARD.P)
    else:
        mode, results = sample(Row(BOARD.header), [(t, ray+t, 1) for t in ticks], backend)
    if "".join(results) != clocks[:128]:
        raise AssertionError("independent strip replay disagreed")
    return mode


def common(width, clocks):
    """Test one literal copy. The Lean existence proof allows extra copies."""
    k = 6*width+7
    if len(clocks) != 2 << k:
        raise ValueError("incorrect period")
    trials = {w: scan(w) for w in words(width)}
    first = (1 << (2*(k-1)))+(1 << (k-1))+(1 << k)
    for trial in trials.values():
        b = trial.output[0]
        address = trial.base+trial.read
        if (clocks[address % len(clocks)] == b or
                clocks[(address+(1 << k)) % len(clocks)] != b or
                trial.read+(1 << k) > first):
            raise AssertionError("generated head or time bound failed")
    for date in range(first, first+len(clocks)):
        if all(clocks[(trial.base+date) % len(clocks)] == trial.output[0]
               for trial in trials.values()):
            return trials, date
    raise LookupError("no common date for one literal copy")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(1, 2))
    parser.add_argument("binary_path")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    ray, clocks = strip(args.width, args.binary_path)
    mode = verify(ray, clocks, args.backend)
    trials, date = common(args.width, clocks)
    print(f"ray {ray}, period {len(clocks)} strobes, checked prefix with {mode}")
    print(f"common strobe {date}, common tick {date*BOARD.P}")
    for bits, trial in trials.items():
        print(bits, trial, "raw", clocks[(trial.base+date) % len(clocks)])
