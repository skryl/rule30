"""Eight direct Rule 30 visits with a common encoded Toffoli truth table."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_write as write
from research.general.orbits.orbits import sample


def orientations(table):
    """Enumerate polarities from four measured controls in low-bit-first order."""
    if len(table) != 4 or set(table)-{"0", "1"}:
        raise ValueError("four control bits required")
    for p, q, c in product(range(2), repeat=3):
        if all(int(table[(a ^ p)+2*(b ^ q)]) == c ^ (a & b)
               for a, b in product(range(2), repeat=2)):
            yield p, q, c


def decode(before, after, taps, signs):
    """Verify all outputs at adjacent dates, including the translated copies."""
    i, j, d = taps
    p, q, c = signs
    a, b, z = int(before[i]) ^ p, int(before[j]) ^ q, int(before[d]) ^ c
    if int(before[d-1]) or int(before[d-2]) != c ^ (a & b):
        raise AssertionError("wrong physical control")
    if any(after[r+2] == before[r] for r in taps):
        raise AssertionError("a translated copy did not complement")
    out = int(after[i+2]) ^ (1-p), int(after[j+2]) ^ (1-q), int(after[d])
    if out != (a, b, z ^ (a & b)):
        raise AssertionError("wrong reversible table")
    return (a, b, z), out


class Run(NamedTuple):
    backend: str
    visit: int
    taps: tuple
    signs: tuple
    outputs: tuple


def verify(example=0, guard=0, *, ticks=524288, span=214256, backend="auto"):
    base, index, program = write.wake.EXAMPLES[example]
    wave = write.wake.wave
    row = wave.launch(base, index, guard, program, backend=backend)
    start = wave.date(base)
    o, begin = 2*start-908, start+len(program)
    t = begin+ticks
    windows = [(begin, o-begin+1, 1)]
    windows += [(s, o-s, span+3) for s in range(t, t+49)]
    used, raw = sample(row, windows, backend=backend)
    if int(raw[0]) == wave.band(begin, 27):
        raise ValueError("the output matches the background")
    rows = raw[1:]
    # The common first difference survives the next period, which
    # certifies the address before the conservative settling date.
    taps = write.audit(rows, 3)
    phase, table, _ = write.controlled(rows, taps)
    signs, = orientations(table)
    outputs = {}
    for s in range(phase, phase+32, 4):
        inputs, result = decode(rows[s], rows[s+1], taps, signs)
        outputs[inputs] = result
    if len(outputs) != 8 or len(set(outputs.values())) != 8:
        raise AssertionError("not all eight visits observed")
    words = tuple("".join(map(str, outputs[x])) for x in sorted(outputs))
    return Run(used, t+phase, taps, signs, words)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="the second guard and a computed operand too")
    args = parser.parse_args()
    for example, guard in (((0, 0), (0, 1), (2, 0)) if args.full else ((0, 0),)):
        print(example, guard, verify(example, guard), flush=True)


if __name__ == "__main__":
    main()
