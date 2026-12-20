"""Single-order eight-state quotient transducer and causal port certificates.

Run as python -m research.track.spool.quotient to regenerate the local
finite certificates. Lean checks them under arbitrary eastern extensions.
"""

from functools import cache
from typing import NamedTuple

from research import REPO_ROOT
from research.general.lamp_stop import octave, octave_compiler
from research.hidden_tile.follow.hidden_tile_follow_tap import _path


def _part(bit):
    return "ag" if bit else "ai"


@cache
def pivot(bit, i):
    """The visible strip at age 63. Four arrivals have not entered yet."""
    first = octave.LANE["a"][0]
    time = octave.LANE["a"][i]
    word = octave.plate(_part(bit))
    for t in range(first, min(first+63, time)):
        word = octave.tick(word | octave.pair(t) << octave.WIDTH) & octave.MASK
    if time > first+63:
        return word, octave.WIDTH, 0
    n, code = octave.CODE[octave.STATE[time % 34]]
    return _path(word | code << octave.WIDTH, octave.WIDTH+n,
                 (1 << 64)-1, 63+first-time, time+13)


def changed(u):
    """Exchange arrivals zero and one by one toggle at age 63, site j−4."""
    word, n, _ = pivot(True, int(not u))
    target = octave.LANE["g"][int(u)]
    answer, width, proof = _path(
        word ^ 1 << 1127, n, (1 << 64)-1, 834+target-30, 80)
    size, code = octave.CODE[octave.STATE[target % 34]]
    assert width >= size and answer % (1 << size) == code
    return proof


def probe(bit, i):
    """Direct physical site j−4 at age 63 of the chosen operation."""
    return pivot(bit, i)[0] >> 1127 & 1


def execute(word, state):
    for op in word:
        state = octave.action(op, state)
    return state


@cache
def rotate(k):
    edges = (("s01",), ("s12",), ("s23",), ("s34",), ("s34", "r345"),
             ("s56",), ("s67",))[:k]
    word = sum(reversed(edges), ())
    return word+("idle",)*(8-len(word)), sum(edges, ())+("idle",)*(8-len(word))


DISPATCH = ("merge s34 s23 s12 merge s34 s23 merge s34 r345 s56 s67 "
            "merge s34 r345 s56 merge s34 r345 merge r345 s56 s67").split()


def scan(d, bits):
    state = 0
    for b in bits:
        state = execute(rotate(d)[0] if b else ("idle",)*8, state)
    return state


def single(bits, divisor=7, multiplier=15):
    """Run actual command maps, using a physical pivot at each output."""
    bits = tuple(map(int, bits))
    if not 1 <= divisor <= 7 or multiplier <= 0 or set(bits)-{0, 1}:
        raise ValueError("expected a binary tape, D in 1..7 and A positive")
    d = divisor-1
    state = execute(DISPATCH, scan(d, bits))
    tape = []
    for b in bits:
        op = "s34" if b else "s56"
        for i in range(multiplier+1):
            forward, backward = rotate(d if i else 7)
            state = execute(forward, state)
            tape.append(probe(b, state))
            state = execute((op, op), state)
            if i == multiplier and b:
                backward = ("idle",)*8
            state = execute(backward, state)
    return state == 0, tuple(tape)


SAVE = (3, 2, 1, 4, 5, 6, 7)
STEP = (1, 2, 3, 0, 5, 4, 6)
KEYS = (2, 4, 6, 0)


@cache
def _action(table, state):
    return execute(octave_compiler.program(table), state)


@cache
def _load(k, bit):
    def lane(q):
        i = STEP[q] if k == 2 and bit else q
        return 0 if bit and i == k else SAVE[i]
    return tuple(lane(min(i, 6)) for i in range(8))


class Output(NamedTuple):
    first: tuple
    second: tuple
    state: int
    alarm: bool


def linked(bits, *, erase=None):
    """Two issued mask reads per cell. Optional erase is a one-cell trial.

    Interior operations use the exact eight-way compiler and transition
    maps. At both observations replay the corresponding local Rule 30
    plate. The Lean theorem establishes the common continuous trajectory.
    """
    bits = tuple(map(int, bits))
    if set(bits)-{0, 1}:
        raise ValueError("expected a binary tape")
    state = _action((0, 6, 4, 6, 6, 6, 6, 6), scan(3, bits))
    first, second = [], []
    if erase is not None and not 0 <= erase < 4*len(bits):
        raise ValueError("erasure index outside the first strip")
    for b in bits:
        for k in KEYS:
            state = _action(_load(k, b), state)
            lit = probe(True, state)
            if len(first) == erase:
                if not lit or k != 0:
                    raise ValueError("only populated pair slots accept an erasure")
                changed(True)
                lit, state = 0, 1
            first.append(lit)
            state = execute(("s34", "s34"), state)
            second.append(probe(k != 2, state))
            op = "s56" if k == 2 else "s34"
            state = execute((op, op), state)
            state = _action((k, 2, 1, 0, 3, 4, 5, 6), state)
    alarm = _action((0, 1, 1, 1, 1, 1, 1, 1), state) == 1
    return Output(tuple(first), tuple(second), state, alarm)


def lean():
    lines = [
        "import Rule30.TrackSpoolQuotientTap",
        "",
        "/- Generated by research/track/spool/quotient.py. -/",
        "namespace Rule30.TrackSpool.Quotient.Tap",
        "open Grid.Revisit.PhaseCounter",
        "",
        "def prep : Bool → Nat",
    ]
    for bit in (False, True):
        lines.append(f"  | {str(bit).lower()} => {hex(octave.plate(_part(bit)))}")
    for name, index in (("width", 1), ("pivot", 0), ("left", 2)):
        lines.extend(["", f"def {name} : Bool → S → Nat"])
        for bit in (False, True):
            for i in range(8):
                value = pivot(bit, i)[index]
                lines.append(f"  | {str(bit).lower()}, {i} => {hex(value)}")
    lines.extend(["", "def right : Bool → Nat"])
    for bit in (False, True):
        lines.append(f"  | {str(bit).lower()} => {hex(changed(bit))}")
    lines.extend([
        "",
        "set_option maxRecDepth 24000",
        "set_option maxHeartbeats 200000000",
        "set_option exponentiation.threshold 2000",
        "set_option Elab.async false",
        "",
        "theorem steady : ∀b,Wheel.steady .second (prep b) 63=true := by",
        "  decide +kernel",
        "",
        "theorem seen : ∀b i,before b i (prep b) (width b i) (pivot b i) (left b i)=true := by",
        "  decide +kernel",
        "",
        "theorem flipped : ∀u,after u (width true (start u)) (pivot true (start u)) (right u)=true := by",
        "  decide +kernel",
        "",
        "end Rule30.TrackSpool.Quotient.Tap",
        "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    (REPO_ROOT / "Rule30" / "TrackSpoolQuotientTapCheck.lean").write_text(lean())
