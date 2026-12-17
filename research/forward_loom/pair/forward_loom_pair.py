"""Two literal passes over a word for the 00,11,empty,empty cyclic tag program."""
from argparse import ArgumentParser

from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary


PROGRAM = Program(("00", "11", "", ""))
KEEP = (0, 1, 2)
READ = ((0, 2, 1), (0, 2, 0), (0, 0, 0), KEEP)
REVISIT = (0, 0, 2)


def commands(word):
    """A fixed letter per bit, indexed by its slot and the word length."""
    binary(word)
    return [READ[i%4] if b == "1" else KEEP for i, b in enumerate(word)] + [
        REVISIT if len(word)%2 == 0 and i%4 == 1 and b == "1" else KEEP
        for i, b in enumerate(word)]


def initial(word):
    return (1, 2, 2, 1)[len(word)%4]


def encode(word, *, through=None):
    return switch.encode(switch.build(commands(word)), initial(word), through=through)


def reference(word):
    """Independent source check, including nonempty cycles."""
    seen = set()
    for p, w in PROGRAM.states(word, 4*len(word)+8):
        if p == 2 and w.startswith("1"):
            return True
        if not w or (p, w) in seen:
            return False
        seen.add((p, w))
    raise AssertionError("source failed to settle")


def tape(bits):
    return "".join(b+"000" for b in binary(bits))+"0100"


def replay(word, *, edit=None, backend="auto", full=True):
    """Use the exact light cone of all probes. An edit is a separate trial."""
    plan = commands(word)
    ops = switch.build(plan)
    launch = initial(word)
    d = 5434*len(ops)
    cut = 8+2717*len(ops)
    flip = None
    if edit is not None:
        if (not word.endswith("0100") or len(word)%4 or word != tape(word[:-4:4])
                or edit not in range(len(word)//4)):
            raise ValueError("edit must be a frame boundary in the parity family")
        flip = (1248*edit, cut-624*edit+2)
    probes = [(312*i, cut-156*i+2, 3) for i in range(2*len(word)+1)]
    if full:
        horizon = d+120
        alarms = [(t, -2, 4) for t in range(horizon+1)]
        row = encode(word, through=horizon)
        windows = sorted(alarms+probes)
    else:
        # The last probe's lower cone extends 117 cells per raw operation.
        raw = ""
        for op in reversed(ops):
            letter = switch.KEY[op]
            raw = switch.invert(raw, 78)+switch.plate(7, 117-len(letter))+letter
        row = Row(raw+switch.bits(switch.PROFILE[launch][0], 10), cut-len(raw))
        windows = probes
    mode, cells = sample(row, windows, backend, flip=flip)
    v = dict(zip(windows, cells, strict=True))
    state = launch
    trace = []
    for i, key in enumerate(probes):
        if v[key][::2] != ("01", "00", "10")[state]:
            raise AssertionError(("register", key, state, v[key]))
        trace.append(state)
        if flip and flip[0] == key[0]:
            state = 3-state
        if i < 2*len(word):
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
