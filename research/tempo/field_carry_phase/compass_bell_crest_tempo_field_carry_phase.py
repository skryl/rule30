"""Cyclic tag source with a locally editable phase and a stationary heartbeat."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.compass_queue.flare_column.compass_queue_flare_column import clock_break, watch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


H = "10000000"
S = "00010000"
TAIL = "00011000"
PIECE = ("00000000", "1000")
PROGRAM = Program((H+H, *PIECE, S, H, "", "", ""))


def literal(word):
    return "".join(("01000000", "00100000")[int(b)] for b in binary(word)) + TAIL


def configure(tape):
    """Install by taking one position per original data block."""
    k = max(0, (len(binary(tape))-1)//8)
    return ((12, 0),)*(k//128) + tuple((6, int(tape[8*i+2])) for i in range(k)) + ((8, 1),)


def source(word, edit=None):
    """Run the tag table. Optionally change phase by four at the named command."""
    tape = literal(word)
    t = len(tape)
    path = list(PROGRAM.states(tape, t))
    if any(p == 7 and w.startswith("1") for p, w in path[:-1]):
        raise AssertionError("marked during input pass")
    p, w = path[-1]
    if w != "".join(PIECE[int(b)] for b in word) + S+H:
        raise AssertionError("incorrect written tape")
    commands = []
    for i, b in enumerate(word):
        if i == edit:
            p ^= 4
        if p not in (0, 4) or w[0] != b:
            raise AssertionError(("not at a generated command", p, w))
        commands.append((t, p, int(b)))
        size = len(PIECE[int(b)])
        steps = list(PROGRAM.states(w, size, p))
        if any(r == 7 and u.startswith("1") for r, u in steps[:-1]):
            raise AssertionError("early mark")
        p, w = steps[-1]
        t += size
    if not w.startswith(S):
        raise AssertionError("missing probe")
    p, w = list(PROGRAM.states(w, 3, p))[-1]
    if edit == len(word):
        p ^= 4
    commands.append((t+3, p, int(w[0])))
    if p == 3:
        # Check a whole subsequent generation independently of the phase formula.
        n = (len(w)-5)//8
        state = list(PROGRAM.states(w, len(w), p))[-1]
        if n < 1 or state != (0, S+H*(2*n)):
            raise AssertionError(("failed to renew", n, state))
    return tuple(commands)


def glyph(window):
    z = list(map(int, binary(window)))
    head = int(z[4] or not z[3])
    terminal = int((not z[0] and not z[3]) or z[1])
    return 4*(z[6] ^ head)+3*terminal, head


def panels(row, cards, backend, flip=None):
    """Sample both candidate dates before selecting one from the observed first tap."""
    windows = []
    k = len(cards)
    for i in range(k):
        t = carry.PERIOD*i
        j = 159+15637*k-carry.STRIDE*i
        windows += [(t, j, 1), (t+1100, j-1076, 17),
                    (t+1101, j-1100, 44), (t+1103, j-1100, 44)]
    windows.append((carry.PERIOD*k, 142+14456*k, 18))
    mode, states = sample(row, windows, backend, flip=flip)
    records = []
    for i, (gate, b) in enumerate(cards):
        s, x, early, late = states[4*i:4*i+4]
        a = 1-int(x[13])
        if int(s) != a or x != carry.expected(2*a+16*b):
            raise AssertionError(("unmatched Queue job", i, s, x))
        d, y = (1, early) if a else (3, late)
        if y[24+d:41+d] != carry.expected(3+16*b):
            raise AssertionError(("unmatched second launch", i, d, y))
        if gate == 12:
            continue
        t, j = windows[4*i+2][0]+d-1, windows[4*i+2][1]
        bits = y[:7]
        if flip == (t, j+6):
            # sample() returns the row immediately before its same-tick change.
            bits = bits[:6]+str(1-int(bits[6]))
        records.append((t, j, *glyph(bits)))
    if int(states[-1][:17][::-1], 2) != 9937:
        raise AssertionError(("bad key", states[-1]))
    return mode, tuple(records), int(states[-1][-1])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    source: tuple
    contacts: tuple
    flip: tuple | None
    key: int
    missing: int | None
    alarm: int | None


def replay(word, *, edit=None, backend="auto", short=False):
    """Index the generated commands from zero, including the terminal probe."""
    if edit is not None and not 0 <= edit <= len(word):
        raise ValueError("edit outside the generated commands")
    cards = configure(literal(word))
    row = carry.board(0, cards)
    mode, contacts, key = panels(row, cards, backend)
    flip = None
    if edit is not None:
        t, j, _, _ = contacts[edit]
        flip = (t, j+6)
        mode, contacts, key = panels(row, cards, backend, flip)
    commands = source(word, edit)
    if [c[1:] for c in commands] != [c[2:] for c in contacts]:
        raise AssertionError(("wrong local reading", commands, contacts))
    if key != int(commands[-1][1:] == (7, 1)):
        raise AssertionError(("wrong key", commands[-1], key))
    lost = alarm = None
    if not short:
        d = 314+30580*len(cards)
        _, steps = sample(row, [(i, -2, 5) for i in range(d+23)], backend, flip=flip)
        y = "".join(w[4] for w in steps)
        if y[:11] != "01111011111" or clock_break(y) != ((d, "1", "0") if key else None):
            raise AssertionError(("bad heartbeat", y[:11], clock_break(y), key))
        lost = watch(y)
        alarm = next((i for i, w in enumerate(steps) if w[:4] == "0011"), None)
        if (lost, alarm) != ((d, d+1) if key else (None, None)):
            raise AssertionError(("wrong detector", lost, alarm))
    return Result(mode, len(row.data), commands, contacts, flip, key, lost, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, backend=args.backend, short=args.short))
