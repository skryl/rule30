"""Execute a finite Switch program and watch the clock at site 2.

The command installer is independent of the initial register and of
all optional pin interventions. The diagnostic mode applies one flip
per requested instruction after sampling that frame.
"""
from argparse import ArgumentParser

from research.flare.pin.flare_pin import KEY, bit, place
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import base, bits, strip
from research.quick_library.steer_duet.quick_library_steer_duet import CODES
from research.quick_library.steer_switch.quick_library_steer_switch import MODES, OPS, PINS, act
from research.general.rule30.rule30 import Row, binary


def period(n):
    return 81*n+2


def origin(n):
    return place(period(n))+1+30*n


def _back(target, t, a, b):
    """Pull target[0 .. end] back along its right boundary for t ticks.

    Columns a, b pack the two neighboring rays at times 0 through t-1,
    earliest time in the low bit. target is in increasing site order.
    """
    mask = (1 << t)-1
    shifts = [1 << k for k in range((t-1).bit_length())]
    out = bytearray(len(target)-t)
    for i in reversed(range(len(out))):
        x = a | b
        for k in shifts:
            x ^= x >> k
        if target[i+t] == "1":
            x ^= mask
        a, b = x, a
        out[i] = 48+(x & 1)
    return out.decode()


def layout(ops):
    """Return sites 1 through J-1 for the fixed west and these commands."""
    j = origin(len(ops))-30*len(ops)
    # The last two ticks deliver the data complement at j-1.
    target = "".join(str(bit(83+i-(j-10))) for i in range(1, j-10))+KEY
    west = _back(target, 2, 3, 0)+strip(-3, 3)
    # These two rays are the same for every instruction and register.
    a, b = [sum(base(q-24*t) << t for t in range(81)) for q in (-113, -112)]
    for o in reversed(ops):
        j += 30
        west = (_back(west[:-2], 81, a, b) + strip(-113, 104)
                + bits(OPS[o], 7) + strip(-2, 2))
    if len(west) != j-1:
        raise AssertionError("bad deck length")
    return west


def install(ops, state, suffix=""):
    if state not in (0, 1) or any(o not in OPS for o in ops):
        raise ValueError("expected one bit and known instructions")
    data = layout(ops)+CODES[MODES[state]]+binary(suffix)
    return Row(data, 1, "".join(str(bit(38-i)) for i in range(143)))


def replay(ops, state, suffix="", *, edits=(), backend="auto"):
    row = install(ops, state, suffix)
    n = len(ops)
    effective = list(ops)
    flips = []
    for i, pin in edits:
        if not 0 <= i < n or pin not in PINS or effective[i] != ops[i]:
            raise ValueError("duplicate instruction or unknown pin")
        offset, a, b = PINS[pin]
        if ops[i] not in (a, b):
            raise ValueError("instruction does not expose the requested pin")
        effective[i] = b if ops[i] == a else a
        flips.append((81*i, origin(n)-30*i-offset))
    expected = {}
    for i in range(n+1):
        j = origin(n)-30*i
        code = CODES[MODES[state]]
        expected[81*i, j, len(code)] = code
        expected[81*i, j+1, 1] = str(int(state))
        if i < n:
            expected[81*i, j-9, 7] = bits(OPS[ops[i]], 7)
            state = act(effective[i], state)
    t = period(n)
    a = place(t)
    expected[t, a-9, 10] = KEY+str(1-state)
    due = t+2*a-3
    windows = sorted([*expected, *((u, 2, 1) for u in range(due+45))])
    runner, values = sample(row, windows, backend, flips=sorted(flips))
    clock = []
    for key, word in zip(windows, values):
        if key[1] == 2:
            clock.append(word)
        elif expected[key] != word:
            raise AssertionError((key, word, expected[key]))
    miss = next((i for i, b in enumerate(clock) if int(b) != bit(40+39*i)), None)
    first = next((i for i in range(1, len(clock)) if clock[i-1] == clock[i] == "0"), None)
    want = None if state else due
    if first != want or miss != want:
        raise AssertionError((first, miss, want))
    return runner, state, first


def listen(word, *, diagnostic=False, backend="auto"):
    """Use one keep per slot, dropping its j-6 pin on a high input."""
    ops = ["keep" if b == "0" or diagnostic else "clear" for b in binary(word)]
    edits = [(i, "and") for i, b in enumerate(word) if diagnostic and b == "1"]
    return replay(ops, 1, edits=edits, backend=backend)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="00100")
    cli.add_argument("--diagnostic", action="store_true")
    args = cli.parse_args()
    print(listen(args.word, diagnostic=args.diagnostic))
