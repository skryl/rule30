"""Two physical inputs, a chain of westward packets and a site-zero test.

Run a three-entry cyclic tag pilot with a decidable marked language.
Only the encoder uses the inverse operation. The replay independently
checks real Rule 30 rows including the complete temporal alarm trace.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits import orbits
from research.motor.landing.motor_landing import INVERSE, anchor, mark
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Program, Row, binary

SOURCE = Program(("001", "010010", ""))


def blocks(data):
    """No initially marked positions. Only generated ones can mark."""
    return "".join("100" if bit == "1" else "010" for bit in binary(data))


def controls(tape):
    """Keep the phase of the rear fixed. Every slot uses two gates."""
    rear = len(binary(tape)) % 3
    return "".join("01" if b == "1" and j % 3 in (rear, 2) else "11"
                   for j, b in enumerate(tape)) + "1"


def _back(raw, ticks):
    """Find the initial lower field from the clock 01, 10, 11, 00."""
    pad = -len(raw) % 8
    data = bytearray(int(raw[::-1]+"0"*pad, 2).to_bytes((len(raw)+pad)//8, "big"))
    for t in reversed(range(ticks)):
        right = (2, 1, 3, 0)[t % 4]
        for i, byte in enumerate(data):
            data[i] = right = INVERSE[byte | ((right & 3) << 8)]
    return bits(int.from_bytes(data, "big") >> pad, len(raw))


def launch(arms, b=0, gap=0, wake=""):
    """The last arm writes into the motor. Earlier arms feed the next packet."""
    if not binary(arms) or gap < 0 or b not in (0, 1):
        raise ValueError("need nonempty arms, nonnegative gap and one input bit")
    ticks = 4*gap+5
    ray = anchor(ticks*len(arms))
    raw = strip(36-ray, ray-36) + bits(mark(0), 37)
    for a in reversed(arms):
        raw = _back(raw, ticks) + "01101" + a + "0"*(8*gap) + "1100"
    return Row(raw[:-1]+str(int(b))+binary(wake), 0, WEST_TAIL)


@dataclass(frozen=True)
class Result:
    runner: str
    gates: int
    width: int
    last_write: int
    output: int
    first_alarm: int | None
    through: int


def replay(arms, b=0, gap=0, wake="", *, backend="auto", flip=None):
    """Check every clock tick and packet. flip selects one separate diagnostic."""
    seed = launch(arms, b, gap, wake)
    step = 4*gap+5
    duration = step*len(arms)
    target = anchor(duration)
    top = target+2*duration
    decision_site = target+duration-36
    checks = {}
    diagnostic = None
    if flip is not None:
        if not 0 <= flip < len(arms)-1:
            raise ValueError("only intermediate writes can be flipped")
        diagnostic = ((flip+1)*step, top-(flip+1)*step)
    for j, a in enumerate(arms):
        t = j*step
        r = top-t-2*step
        for k in range(gap+1):
            # The diagnostic simulator samples the old value before a flip.
            packet = b ^ (k == 0 and diagnostic == (t, top-t))
            checks[t+4*k, r+4*k+1, 2*step-8*k] = (
                "01101" + a + "0"*(8*(gap-k)) + "110" + str(int(packet)))
        for k in range(step-1):
            checks[t+k, r+k+1, 2] = ("01", "10", "11", "00")[k % 4]
        b = int(a == "1" and not b)
        checks[t+step-1, r+step-1, 4] = f"10{1-b}1"
        checks[t+step, r+step, 1] = str(b)
        b ^= flip == j
    checks[duration, decision_site-137, 175] = strip(-137, 137)+bits(mark(b), 38)
    checks[duration+11, decision_site+27, 1] = str(b)
    through = duration+220+65*((decision_site+18)//19)
    column = [(t, 0, 1) for t in range(through+1)]
    windows = sorted(set(checks) | set(column))
    runner, values = orbits.sample(seed, windows, backend, flip=diagnostic)
    cells = dict(zip(windows, values))
    for key, word in checks.items():
        assert cells[key] == word, (key, word, cells[key])
    alarm = first("".join(cells[p] for p in column))
    assert (alarm is not None) == bool(b)
    assert alarm is None or alarm >= duration+11
    return Result(runner, len(arms), len(seed.data), duration, b, alarm, through)


def pilot(tape, gap=0, *, backend="auto"):
    """Independently scan the source pass and its children for the first mark."""
    result = replay(controls(tape)+"1", gap=gap, backend=backend)
    mark_step = next((i for i, (phase, w) in enumerate(SOURCE.states(tape, 7*len(tape)))
                      if phase == 2 and w.startswith("1")), None)
    assert bool(result.output) == (mark_step is not None)
    return mark_step, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0010")
    parser.add_argument("--raw", action="store_true", help="use the literal source tape")
    parser.add_argument("--gap", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    tape = binary(args.word) if args.raw else blocks(args.word)
    step, result = pilot(tape, gap=args.gap, backend=args.backend)
    print(f"Tape {tape!r}, first source mark {step}")
    print(result)
