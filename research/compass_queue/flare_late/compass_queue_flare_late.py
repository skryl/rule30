"""A two-tick Queue launches a physical alarm on a generated head.

The default replay uses zero hold. This suffices for the actual generated
contact on input "1". For longer inputs, wait() gives a length-only hold
that places suffix processing after the first marked launch.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", ""))
KEEP = (0, 1, 2)
YES = (0, 0, 0)


def wait(n):
    if n < 0:
        raise ValueError("negative length")
    return 0 if n <= 1 else 1 << (6*n+3)


def first_mark(word):
    """The first actual source launch, with input-relative physical time."""
    u = binary(word)
    for i in range(len(word)+2):
        if not u:
            return None
        if i % 2 and u[0] == "1":
            return i, 2*(launch(3*i, u)-launch(0, word)), u
        u = u[1:] + (PROGRAM.rules[i % 2] if u[0] == "1" else "")
    raise AssertionError("missed source bound")


def commands(word, hold=0):
    if hold < 0:
        raise ValueError("negative hold")
    return switch.build([KEEP]*hold+[YES if b == "1" else KEEP for b in binary(word)[2:]])


def payload(word):
    upper = evolve(0x8EA, 2*(launch(0, word) % 32))
    return (upper << 59) | 0x5A55FB3C1CDCCA4


def geometry(ops):
    return 143*(19*len(ops)+206), 5434*len(ops)+59399


@lru_cache(maxsize=10)
def strip(ops, through):
    """Common lower program. Optionally restrict it to the sampled cone."""
    shift, total = geometry(ops)
    coast = 206*(len(ops)+11)
    raw = switch.plate(124-39*coast, 39*coast)
    for op in reversed(ops):
        key = switch.KEY[op]
        raw = switch.invert(raw, 78)+switch.plate(7, 117-len(key))+key
    raw = switch.invert(raw, 483)+switch.plate(124-40*483, 483)
    if len(raw) != total+shift:
        raise AssertionError("incorrect controller alignment")
    # Toggle.below gives equality to the period below site 6-32*total.
    width = 31*total+2
    if through is not None:
        if through < total:
            raise ValueError("sample horizon precedes the western release")
        width = min(width, 10+through-total)
    return switch.west(total, width)+raw


def encode(ops, word, *, through=None):
    shift, total = geometry(ops)
    low = strip(ops, through)
    start = 8+shift-len(low)
    phase = 116-39*total+start
    return Row(low+f"{payload(word):071b}"[::-1], start, switch.plate(phase-143, 143)[::-1])


def replay(ops, word, *, edit=False, backend="auto"):
    """One orbit with an optional separate single-site intervention."""
    shift, total = geometry(ops)
    horizon = total+54
    row = encode(ops, word, through=horizon)
    alarms = [(i, -2, 4) for i in range(horizon+1)]
    tops = [(t, shift+67+t, 12) for t in (0, 1, 2, 4, 32, 66, 98)]
    tags = [(483+78*i, shift+8-39*i+2, 3) for i in range(len(ops)+1)]
    packet = (483, shift+8, 10)
    windows = sorted(tops+tags+[packet]+alarms)
    mode, cells = sample(row, windows, backend, flip=(98, shift+165) if edit else None)
    v = dict(zip(windows, cells, strict=True))
    y, header, y2, y4, y32, zero, one = [int(v[x][::-1], 2) for x in tops]
    if (y != payload(word) >> 59 or header >> 10 & 1 != 1 or
            (y ^ y2) >> 9 or (y ^ y4) >> 7 != 1 or (y ^ y32) != 1):
        raise AssertionError("clock, program or taps")
    if zero ^ one != 1 or one & 1 != int(word[1:2] != "1"):
        raise AssertionError("wrong moving tap")
    state = 0 if "1" in word[int(edit):2] else 2
    if int(v[packet][::-1], 2) != (49 if state == 0 else 429):
        raise AssertionError(("packet", v[packet], state))
    trace = []
    for i, key in enumerate(tags):
        if v[key][::2] != ("01", "00", "10")[state]:
            raise AssertionError(("register", key, state, v[key]))
        trace.append(state)
        if i < len(ops):
            state = switch.OPS[ops[i]][state]
    first = next((i for i, j, n in alarms if v[i, j, n] == "0011"), None)
    if first != (total+16 if state == 0 else None):
        raise AssertionError(("alarm", first, total+16, state))
    return mode, tuple(trace), first


def check(word, *, edit=False, hold=0, backend="auto"):
    result = replay(commands(word, hold), word, edit=edit, backend=backend)
    reference = first_mark("0"+word[1:] if edit and word else word)
    if (result[2] is None) != (reference is None):
        raise AssertionError(("source", word, result))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--hold", type=int, default=0)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("ordinary source", first_mark(args.word))
    print("edited" if args.edit else "ordinary",
          check(args.word, edit=args.edit, hold=args.hold, backend=args.backend))
