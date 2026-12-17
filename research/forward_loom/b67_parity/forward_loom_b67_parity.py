"""An active B67 fork with one physical print site per selected bit.

The board builder receives only the parity input, payload and a dormant
continuation. It neither evaluates the input nor runs the cyclic tag tape.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.dispatch.forward_loom_bobbin_dispatch import board as dispatch, start, tempo
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import RHYTHM, release

TOY = "1011"
SEED = "0011111"
X = ("10000000", "01000000")
Y = ("00100000", "00010000")
Z = "0000"


def table(payload):
    y = "".join(Y[int(b)] for b in binary(payload))
    return (Y[0]+Z, Y[1]+Z, X[0], X[1], Y[0]+Z, y+Z, "", "")


def board(w, v=SEED, payload=TOY):
    """West is a 143-period stock. Only the literal payload fills the header."""
    controls = "".join("00"+b for b in binary(w))+"".join(b+"0"+b for b in binary(v))
    row = dispatch(0, controls)
    size = start(len(w)+len(v))+46-row.start
    return Row(row.data[:size]+"".join(table(payload)), row.start, row.left)


@dataclass(frozen=True)
class Reading:
    backend: str
    flags: str
    printed: str
    loss: int | None
    alarm: int | None


def replay(w, v=SEED, payload=TOY, *, flip=None, backend="auto"):
    """Check the permanent listener through the first possible hit, every tick."""
    row = board(w, v, payload)
    if flip is not None and not 0 <= flip < len(w):
        raise ValueError("flip must name a parity write")
    n = len(w)+len(v)
    j = start(n)
    edit = None if flip is None else (33*flip+32, j+31-15*flip)
    flags = [(33*k, j+45-15*k, 1) for k in range(len(w)+1)]
    writes = [(33*k+32, j+31-15*k, 1) for k in range(len(w))]
    output = [(33*k+34, j+32-15*k, 1) for k in range(len(w), n)]
    due = release(tempo(n))
    probes = [(t, -2, 5) for t in range(due+4)]
    windows = sorted(flags+writes+output+probes)
    method, raw = sample(row, windows, backend, flip=edit)
    obs = dict(zip(windows, raw))
    carried = "".join(obs[k] for k in flags)
    printed = "".join(obs[k] for k in output)
    if carried[0] != "0":
        raise AssertionError("initial accumulator")
    for k, (b, x) in enumerate(zip(w, writes)):
        if int(obs[x]) != int(b) ^ int(carried[k]):
            raise AssertionError(("write", k))
        if int(carried[k+1]) != int(obs[x]) ^ (k == flip):
            raise AssertionError(("return", k))
    loss = next((t for t, k in enumerate(probes)
                 if int(obs[k][4]) != RHYTHM >> (t % 11) & 1), None)
    alarm = next((t for t, k in enumerate(probes) if obs[k][:4] == "0011"), None)
    if printed != ("0"*len(v) if carried[-1] == "1" else v):
        raise AssertionError(("output", printed, carried))
    if (loss, alarm) != ((due, due+1) if carried[-1] == "1" else (None, None)):
        raise AssertionError(("detector", loss, alarm))
    return Reading(method, carried, printed, loss, alarm)


def pairs(word):
    return "".join(b+b for b in word)


def word(w, v=SEED, payload=TOY, h=None):
    """A literal tag input before the X encoding. No parity bit is supplied."""
    m = len(binary(payload))//2
    j = payload.rfind("1")
    if len(payload) != 2*m or j < m:
        raise ValueError("need an even payload with a high in its latter half")
    need = 2*m*len(w)+3*m
    if h is None:
        h = (need-1).bit_length()
    if h < 0 or 1 << h < need:
        raise ValueError("insufficient stride")
    stride = 1 << (h+2)
    left = stride//2-m*len(w)-j
    right = (1 << h)-2*m*len(w)
    code = "".join("1" if b == "1" else "0"*(2*m) for b in binary(w))
    tile = "0"*left+"1"+"0"*(stride-left-2*m)
    center = "".join(tile if b == "1" else "0"*stride for b in binary(v))
    return pairs(code+pairs(center)+code+"0"*(2*right))+"0", h


@dataclass(frozen=True)
class Source:
    h: int
    bits: int
    commands: int
    flags: str
    selected: str
    continuation: str
    empty: int | None
    cycle: int | None


def source(w, v=SEED, payload=TOY, h=None):
    """Replay each ordinary tape generation, then follow the toy's sink or loop."""
    raw, h = word(w, v, payload, h)
    rules = table(payload)
    tape = "".join(X[int(b)] for b in raw)
    initial = len(tape)
    phase = commands = 0

    def generation():
        nonlocal tape, phase, commands
        old = tape
        tape = "".join(rules[(phase+i) % 8] for i, b in enumerate(old) if b == "1")
        phase = (phase+len(old)) % 8
        commands += len(old)

    def xword():
        value = "".join(str(X.index(tape[i:i+8])) for i in range(0, len(tape), 8))
        if phase:
            raise AssertionError(("phase", phase))
        return value

    for _ in range(3):
        generation()
    at = 0
    flags = ""
    for b in w+".":
        flags += str(int((phase+at) % 8 == 0))
        if b != ".":
            block = rules[4]*len(payload) if b == "0" else rules[5]
            if not tape.startswith(block, at):
                raise AssertionError(("literal fourth-generation block", at))
            at += len(block)
    generation()
    stride = 1 << (h+2)
    generated = xword()
    selected = generated[stride//2::stride]
    for _ in range(2*(h+2)):
        generation()
    branch = xword()
    if branch != selected.replace("1", payload):
        raise AssertionError(("substitution", branch, selected))
    elapsed = commands
    seen = {}
    empty = cycle = None
    if v == SEED and payload == TOY:
        while tape and (phase, tape) not in seen:
            seen[phase, tape] = commands
            generation()
            if len(seen) > 25:
                raise AssertionError("toy did not close")
        if tape:
            cycle = commands-seen[phase, tape]
        else:
            empty = commands
    return Source(h, initial, elapsed, flags, selected, branch, empty, cycle)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--h", type=int)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--payload", default=TOY)
    parser.add_argument("--continuation", default=SEED)
    args = parser.parse_args()
    values = args.bits, args.continuation, args.payload
    r = replay(*values, flip=args.flip)
    t = source(*values, h=args.h)
    print("Physical", r)
    print("Unedited ordinary tag tape", t)
    if args.flip is None:
        if (r.flags, r.printed) != (t.flags, t.selected):
            raise AssertionError("source mismatch")
        if values[1:] == (SEED, TOY) and (r.alarm is None) != (t.empty is None):
            raise AssertionError("toy alarm mismatch")


if __name__ == "__main__":
    main()
