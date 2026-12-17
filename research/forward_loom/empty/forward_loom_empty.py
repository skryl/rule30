"""A fixed alarm for ordinary empty-tape halting on the 00,11,empty,empty table."""
from argparse import ArgumentParser

from research.forward_loom.pair.forward_loom_pair import KEEP, PROGRAM, initial
from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


TOGGLE = (0, 2, 1)
FOUND = (0, 0, 1)
EMIT = (0, 0, 2)


def commands(word):
    """Only literal bits and their slots, with one reset and one final map."""
    binary(word)
    probe = (TOGGLE, FOUND, KEEP, KEEP)
    seek = [probe[i%4] if b == "1" else KEEP for i, b in enumerate(word)]
    reset = (initial(word) if len(word)%2 == 0 else 0, 0, 0)
    advance = [TOGGLE if b == "1" and i%4 < 2 else KEEP for i, b in enumerate(word)]
    return seek + [reset] + advance + [EMIT]


def encode(word, *, through=None):
    return switch.encode(switch.build(commands(word)), initial(word), through=through)


def reference(word):
    """Check the actual source until empty or repetition, ignoring marked reads."""
    seen = set()
    for p, w in PROGRAM.states(word, 8*(len(word)+2)**2):
        if not w:
            return True
        if (p, w) in seen:
            return False
        seen.add((p, w))
    raise AssertionError("source failed to settle")


def tape(bits):
    return "0100"+"".join(b+"000" for b in binary(bits))


def register(ops, state):
    """Restrict the initial cone to what can affect any register probe."""
    raw = ""
    for op in reversed(ops):
        key = switch.KEY[op]
        raw = switch.invert(raw, 78)+switch.plate(7, 117-len(key))+key
    return Row(raw+switch.bits(switch.PROFILE[state][0], 10), 8+2717*len(ops)-len(raw))


def replay(word, *, edit=None, backend="auto", full=True):
    """Read the register and optionally the whole alarm trace in a finite cone."""
    plan = commands(word)
    ops = switch.build(plan)
    state = initial(word)
    d = 5434*len(ops)
    cut = 8+2717*len(ops)
    probes = [(312*i, cut-156*i+2, 3) for i in range(len(plan)+1)]
    flip = None
    if edit is not None:
        if word != tape(word[4::4]) or edit not in range(len(word)//4):
            raise ValueError("edit must be a generated-pair boundary")
        flip = probes[len(word)+5+4*edit][:2]
    if full:
        horizon = d+120
        alarms = [(t, -2, 4) for t in range(horizon+1)]
        row = encode(word, through=horizon)
        windows = sorted(alarms+probes)
    else:
        row = register(ops, state)
        windows = probes
    mode, cells = sample(row, windows, backend, flip=flip)
    v = dict(zip(windows, cells, strict=True))
    trace = []
    for i, key in enumerate(probes):
        if v[key][::2] != ("01", "00", "10")[state]:
            raise AssertionError(("register", key, state, v[key]))
        trace.append(state)
        if flip and flip[0] == key[0]:
            state = 3-state
        if i < len(plan):
            state = plan[i][state]
    expected = reference(word) ^ (edit is not None)
    if expected != (state == 0):
        raise AssertionError(("source", word, state, expected))
    first = None
    if full:
        first = next((t for t, j, w in alarms if v[t, j, w] == "0011"), None)
        if first != (d+16 if expected else None):
            raise AssertionError(("alarm", first, expected))
    return mode, tuple(trace), first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0100")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--register-only", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, backend=args.backend, full=not args.register_only))
