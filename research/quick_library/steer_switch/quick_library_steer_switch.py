"""One westbound register, arbitrary finite instructions, first-contact reply.

The command installer uses no data bit. The optional one-site flip is
a separate counterfactual run, after sampling the instruction itself.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import base, bits, strip
from research.quick_library.steer_duet.quick_library_steer_duet import CODES, decode, flight
from research.general.rule30.rule30 import Row, binary

OPS = {"clear": 0x30, "keep": 0x38, "toggle": 0x3e, "set": 0x78, "erase": 0x7a}
PINS = {"and": (6, "clear", "keep"), "or": (3, "keep", "set"), "load": (8, "erase", "set")}
MODES = ("fast", "slow")


def home(n):
    return 137+3562*n


def _rewind(changes, shift):
    """One inverse tick relative to the wall at the indicated old phase."""
    lower = min(changes)
    i = max(changes)
    a = base(i-shift)
    b = base(i+1-shift)
    p = q = 0
    out = set()
    while i >= lower or p or q:
        d = (i in changes) ^ (a | b) ^ ((a ^ p) | (b ^ q))
        if d:
            out.add(i-1)
        p, q = d, p
        i -= 1
        a, b = base(i-shift), a
    return out


def deck(ops):
    """Finite program at sites 1 through home(n)-1. No reads of the register."""
    start = home(len(ops))
    changes = set()
    for i in reversed(range(len(ops))):
        j = start-30*i
        if changes:
            for t in reversed(range(81)):
                changes = _rewind(changes, j+25*t)
            if max(changes) > j-114:
                raise AssertionError("preload crossed the seam")
        opcode = OPS[ops[i]]
        for k in range(7):
            if (opcode >> k) & 1 != base(k-9):
                changes.add(j-9+k)
    if changes and min(changes) < start-3432*len(ops):
        raise AssertionError("preload crossed the western guard")
    prefix = list(strip(1, start-1))
    for i in changes:
        prefix[i-1] = str(1-base(i))
    return "".join(prefix)


def install(ops, state, suffix=""):
    if state not in (0, 1) or any(o not in OPS for o in ops):
        raise ValueError("expected a bit and known commands")
    return Row(deck(ops)+CODES[MODES[state]]+binary(suffix), 1, strip(-136, 137)[::-1])


def act(op, s):
    return {"clear": 0, "erase": 0, "keep": s, "set": 1, "toggle": 1-s}[op]


def replay(ops, state, suffix="", *, edit=None, receive=True, backend="auto"):
    """Optional edit is (instruction index, pin name). All coordinates are physical."""
    row = install(ops, state, suffix)
    n = len(ops)
    j = home(n)
    flip = None
    effective = list(ops)
    if edit is not None:
        i, gate = edit
        if not 0 <= i < n or gate not in PINS:
            raise ValueError("unknown pin or instruction index")
        offset, a, b = PINS[gate]
        if ops[i] not in (a, b):
            raise ValueError("instruction does not expose that pin")
        effective[i] = b if ops[i] == a else a
        flip = (81*i, j-30*i-offset)
    expected = {}
    for i in range(n+1):
        head = j-30*i
        code = CODES[MODES[state]]
        expected[81*i, head, len(code)] = code
        expected[81*i, head+1, 1] = str(int(state))
        if i < n:
            expected[81*i, head-9, 7] = bits(OPS[ops[i]], 7)
            state = act(effective[i], state)
    windows = list(expected)
    if receive:
        limit = 81*n+max(flight(m, j-30*n) for m in MODES)
        windows.extend((t, x, w) for t in range(limit+1) for x, w in ((-137, 1), (-1, 8)))
    windows.sort()
    runner, samples = sample(row, windows, backend, flip=flip)
    report = None
    for key, value in zip(windows, samples):
        t, x, _ = key
        if x == -137:
            reference = value
        elif x == -1:
            label = decode(reference, value)
            if report is None and label is not None:
                report = (label, t)
        elif value != expected[key]:
            raise AssertionError((key, value, expected[key]))
    if receive:
        due = (MODES[state], 81*n+flight(MODES[state], j-30*n))
        if report != due:
            raise AssertionError((report, due))
    return runner, state, report


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("ops", nargs="*", default=["keep", "erase", "toggle", "keep"])
    cli.add_argument("--state", type=int, default=1)
    cli.add_argument("--suffix", default="")
    cli.add_argument("--flip", type=int, metavar="INDEX")
    cli.add_argument("--pin", default="load", choices=PINS)
    cli.add_argument("--prefix", action="store_true")
    args = cli.parse_args()
    change = None if args.flip is None else (args.flip, args.pin)
    print(replay(args.ops, args.state, args.suffix, edit=change, receive=not args.prefix))
