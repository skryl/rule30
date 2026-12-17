"""Rekeying a masked FIFO beyond its selected moving ray.

Run the four-symbol writes under every pair of deep-mask edits.
The public deadlines and receiver behavior are Lean results. This
small replay follows the moving panel through the actual selected
head and also tests the shorter residue copy on a native cone.
"""
from dataclasses import dataclass
from itertools import islice

from research.general.orbits.orbits import sample
from research.penta.veil.penta_veil import Q, Rays, compile_row, observe
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("0100", "0001", "", ""))
SELECTED = 3
PERIOD = 4 * 8**SELECTED


def appointment(residue=987, retry=0):
    if not 0 <= residue < PERIOD or retry < 0:
        raise ValueError("need a phase in range and a nonnegative retry")
    span = 8**(2*SELECTED+1+4*SELECTED)
    base = 2*span + PERIOD*retry
    horizon = Q.P*(base+13*PERIOD)+1
    r = next(i for i in range(13) if (base+residue+PERIOD*i) % 13 == 0)
    t = Q.P*(base+residue+PERIOD*r)+1
    site = 15+143*(horizon+1)-t//2+279
    deadline = 28+286*(horizon+1)
    if not (t <= horizon and t % 26 == 1 and t+2*(site-279)-3 == deadline):
        raise AssertionError("misaligned appointment")
    return t, site, deadline


def adjusted(word, toggle):
    """Flip only initial bits on the last two of the four written rays."""
    if word not in ("10", "01") or toggle not in range(4):
        raise ValueError("expected 10 or 01 and a two-bit edit")
    x = compile_row(word)
    data = list(x.data)
    for j, depth in enumerate((48, 54)):
        if toggle >> j & 1:
            i = -x.start-depth
            data[i] = "1" if data[i] == "0" else "0"
    return Row("".join(data), x.start)


def reference(word, backend="auto"):
    """Check the first copy of the selected phase on a native cone."""
    if Q.P != 32 or Q.distance(10) != 39:
        raise AssertionError("geometry")
    t = Q.P*987
    name, (bit,) = sample(adjusted(word, 0), [(t, t-39, 1)], backend)
    if bit != word[0]:
        raise AssertionError("incorrect early copy")
    return name, bit


@dataclass(frozen=True)
class Check:
    word: str
    keys: str
    opening: int
    residue: int
    head: int


def replay(word, toggle):
    """Move the raw suffix through every tick, including all mask reads."""
    x = adjusted(word, toggle)
    frames = list(islice(observe(PROGRAM, Rays(x)), 6))
    if [z.head.bit for z in frames[:2]] != [0, 1]:
        raise AssertionError("bad length markers")
    steps = frames[2:]
    states = list(PROGRAM.states(word, 6))
    if not (states[3][1] == word[0]+"0"+word[1] and
            (states[6][1] == "" if word == "10" else states[6] == states[2])):
        raise AssertionError("source")
    if any(z.head.bit != int(states[i][1][0]) for i, z in enumerate(steps)):
        raise AssertionError("bad generated head")
    keys = [key for step in steps for key in step.keys]
    z = steps[SELECTED]
    if [key.ray for key in keys] != [-34, -39, -48, -54] or keys[-1].tick >= z.head.tick:
        raise AssertionError("bad mask rays")
    strobe = z.head.tick // Q.P
    if strobe % PERIOD != 987 or not z.head.tick+1 < appointment()[0]:
        raise AssertionError("unexpected phase")
    return Check(word, "".join(str(a.bit) for a in keys), z.opening, strobe % PERIOD, z.head.bit)


if __name__ == "__main__":
    print("contact tick, site, deadline", appointment())
    for w in ("10", "01"):
        print(w, reference(w))
        for mask in range(4):
            print(replay(w, mask), flush=True)
