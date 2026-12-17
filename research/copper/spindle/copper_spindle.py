"""Replay the eight-phase Track parity family and its physical register."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.copper.weft.copper_weft import approach, positions, pull
from research.copper.weft_pulse.copper_weft_pulse import onset
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.forward_loom.switch.forward_loom_switch import KEY, PROFILE, build, invert, plate
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary

P = "00100"
TRACK = track(P)


def scale(n):
    return 1 << (max(1, n.bit_length()) + 1)


def source(word):
    """Initial binary tape on the Track machine, with initial control 1."""
    n = len(binary(word))
    e = scale(n)
    left = "0" + "".join((a+"000")*5 for a in word) + "0"*(16*e-15-20*n)
    right = "0" + "".join((str(1-int(a))+"000")*5 for a in word) + "0"*(304*e+15-40*n)
    deck = left + "1000"*(8*e) + right
    return "".join("0"+b for b in deck)+"0"


def generated(word):
    """Actual eight-phase tag commands through the first pair of generations."""
    e = scale(len(word))
    tape = deque(encode(source(word)))
    stamp = 32*(352*e+2-20*len(word))+20+8*(384*e+2)
    index = 8*(8*(6*e)+4)+1
    rules = TRACK.program.rules
    for k in range(stamp):
        if tape.popleft() == "1":
            tape.extend(rules[(4+k) % 8])
    if len(tape) != 8*(384*e+2):
        raise AssertionError("unexpected output length")
    return stamp, index, tape[index]


def reaches(word):
    """Replay the Track transducer to exhaustion or the recurrent five bits."""
    state = 1, source(word)
    for _ in range(max(1, len(word).bit_length())+24):
        state = TRACK.turn(*state)
        if not state[1]:
            return False
        if state == (0, P):
            return True
    raise AssertionError("replay bound was insufficient")


@lru_cache(maxsize=16)
def sector(p, width, b):
    n = width-468
    raw = plate(124-n, n)
    for op in reversed(build([(1, 0, 2) if b == "1" else (0, 1, 2)])):
        key = KEY[op]
        raw = invert(raw, 78)+plate(124-117, 117-len(key))+key
    return pull(raw, 78*p)


def field(word, stationary=False):
    data = binary(word)+"1"
    p = list(positions(len(data)))
    n = p[-1]
    stop = (2535 if stationary else 117)*n
    strips = []
    for j, a in enumerate(data):
        r = p[j+1]-4
        edge = 117*(p[j+2]-4) if j+1 < len(data) else stop
        strips.append(sector(r, edge-117*r, a))
    raw = (approach(n) if stationary else "")+"".join(reversed(strips))
    return Row(raw+bits(PROFILE[0][0], 10), 8+2717*n-len(raw))


@dataclass(frozen=True)
class Replay:
    backend: str
    command: int
    index: int
    generated: str
    phases: str
    closing: str
    first: int | None


def replay(word, backend="auto", *, edit=None, stationary=False):
    if edit is not None and not 1 <= edit <= len(word):
        raise ValueError("edit must name a nonempty prefix")
    p = list(positions(len(word)+1))
    n = p[-1]
    row = field(word, stationary)
    windows = [(78*q, 12+2717*n-39*q, 1) for q in p]
    flip = windows[edit][:2] if edit is not None else None
    used, values = sample(row, windows, backend, flip=flip)
    cells = list(values)
    if edit is not None:
        cells[edit] = str(1-int(cells[edit]))
    event = None
    if stationary:
        _, trace = sample(row, ((t, 2, 1) for t in range(5434*n+20)), backend, flip=flip)
        event = onset(trace)
    stamp, index, value = generated(word)
    if reaches(word) != bool(int(value)):
        raise AssertionError("inconsistent source replay")
    if int(cells[-2]) != (int(value) ^ (edit is not None)) or cells[-1] == cells[-2]:
        raise AssertionError("incorrect register")
    if stationary and event != (5434*n+15 if cells[-1] == "1" else None):
        raise AssertionError(event)
    return Replay(used, stamp, index, value, "".join(cells[:-1]), cells[-1], event)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--stationary", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, args.backend, edit=args.edit, stationary=args.stationary))
