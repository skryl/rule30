"""Compile the two one-shot phase-34 timeout plates and check open tails."""

from argparse import ArgumentParser

from research import REPO_ROOT
from research.hidden_tile.follow.hidden_tile_follow_phase import (
    CODE, SPAN, effective, layers, pair, tick,
)
from research.hidden_tile.follow.hidden_tile_follow_tap import _path

WIDTH = SPAN[1]
CHECK = REPO_ROOT / "Rule30/LampStopOctaveTimeoutCheck.lean"


def cells(positive):
    """Patch cells of the standard initial phase-18 plate."""
    return layers(1)[18] ^ ((401 if positive else 33) << 1176)


def wait(positive, delay):
    word = cells(positive)
    for t in range(delay):
        if effective(word) != pair(31+t):
            raise AssertionError(("early output", t))
        word = tick(word | (pair(18+t) << WIDTH)) % (1 << WIDTH)
    return word


def certificate(positive, delay):
    """Return output, tail-independent bit margin, and proof data.

    A 34-tick wait has no incoming pulse or other eastern constraint.
    At 0 and 12 ticks we join the standard low and high packets.
    """
    if delay not in (0, 12, 34):
        raise ValueError("expected delay 0, 12 or 34")
    word = wait(positive, delay)
    width = WIDTH
    if delay < 34:
        n, token = CODE["low" if delay == 0 else "high"]
        word |= token << WIDTH
        width += n
    low = delay == (34 if positive else 0)
    state = "low" if low else "high"
    duration = (871 if low else 883)-delay
    result, room, proof = _path(word, width, (1 << 64)-1, duration, 31+delay)
    n, target = CODE[state]
    if room < n or result % (1 << n) != target:
        raise AssertionError(("uncertified output", positive, delay))
    return state, room-n, proof


def lean():
    source = """import Rule30.GridRevisitPhaseWheelRoute

/-!
Two pulse converters based on perturbing an ordinary 1,194-cell phase
section near its eastern boundary. Both wait on the same idle border
for up to 34 ticks. From then on their outputs are already forced,
independently of the entire eastern continuation.

Generated certificates from research/general/lamp_stop/octave_timeout.py.
-/
namespace Rule30.LampStop.Octave.Timeout
open Grid.Revisit.PhaseCounter
open HiddenFollow.Phase
open TagRelay.Sixteen
open Plan.Packed (join)
set_option exponentiation.threshold 1600
set_option maxRecDepth 24000
set_option maxHeartbeats 180000000
set_option Elab.async false

/-- In the first variant a delay forces false. In the second it forces true. -/
def cells (late : Bool) := body true 18 ^^^ ((if late then 401 else 33) <<< 1176)

def wait (late : Bool) (n : Nat) := Wheel.layer .third (cells late) n

def test (s : State) (t p n q cert : Nat) :=
  clear t p q && Ending.check s.width s.code t n q 0xffffffffffffffff cert

theorem steady (b : Bool) : Wheel.steady .third (cells b) 34=true := by
  cases b <;> decide +kernel

theorem steady₁₂ (b : Bool) : Wheel.steady .third (cells b) 12=true := by
  cases b <;> decide +kernel
"""
    for positive in (False, True):
        b = str(positive).lower()
        for t in (0, 12, 34):
            state, _, proof = certificate(positive, t)
            duration = (871 if state == "low" else 883)-t
            arg = f"(wait {b} {t})"
            width = WIDTH
            if t < 34:
                name = "low" if t == 0 else "high"
                width += CODE[name][0]
                arg = f"(join 1 1194 {arg} State.{name}.code)"
            source += f"""
theorem result_{b}_{t} : test .{state} {duration} {31+t} {width}
    {arg}
    {proof:#x}=true := by decide +kernel
"""
    return source+"\nend Rule30.LampStop.Octave.Timeout\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="regenerate Lean certificate module")
    args = parser.parse_args()
    if args.lean:
        CHECK.write_text(lean())
    else:
        for b in (False, True):
            for t in (0, 12, 34):
                state, margin, _ = certificate(b, t)
                print(f"positive={int(b)} delay={t:2d} output={state:4s} extra certified cells={margin}")
        if CHECK.read_text() != lean():
            raise SystemExit("certificate module differs")
