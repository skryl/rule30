"""Send an actual Relay promotion through a three-state controller."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.pair import forward_loom_pair as pair
from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def geometry(m, length):
    if m < 0 or length < 0:
        raise ValueError("expected nonnegative source and program lengths")
    d = 189+627*(m+1)
    stretch = (d+899)//900
    coast = 206*(length+11*stretch)
    shift = 143*(19*length+206*stretch)
    total = d+78*length+26*coast
    return d, coast, shift, total


@lru_cache(maxsize=6)
def strip(ops, m, through=None, register_only=False):
    """The entire lower strip is independent of the Relay launch bit."""
    d, coast, shift, total = geometry(m, len(ops))
    raw = "" if register_only else switch.plate(124-39*coast, 39*coast)
    for op in reversed(ops):
        key = switch.KEY[op]
        raw = switch.invert(raw, 78)+switch.plate(7, 117-len(key))+key
    raw = switch.invert(raw, d)+switch.plate(124-40*d, d+1)
    if not register_only:
        width = 143*(total//4+1)-total-1
        if through is not None:
            if through < total:
                raise ValueError("the sample horizon must include the command")
            width = min(width, 10+through-total)
        raw = switch.west(total, width)+raw
    return raw


def encode(ops, m, b, *, through=None, register_only=False):
    """Full initial patch by default. A replay may restrict its initial cone."""
    high = relay.encode(relay.tape(m, b))
    _, _, shift, _ = geometry(m, len(ops))
    raw = strip(ops, m, through, register_only)
    start = 9+shift-len(raw)
    return Row(raw+high.data, start, switch.plate(38+start-143, 143)[::-1])


def commands(word):
    """Literal input positions after the first, plus a length-indexed map."""
    binary(word)
    s = pair.initial(word)
    rest = list(enumerate(word[1:], 1))
    return ([(3-s, s, s)] +
            [pair.READ[i%4] if b == "1" else pair.KEEP for i, b in rest] +
            [pair.REVISIT if len(word)%2 == 0 and i%4 == 1 and b == "1" else pair.KEEP
             for i, b in rest])


def replay(ops, m, b, *, edit=False, full=True, backend="auto"):
    if edit and not b:
        raise ValueError("promotion edit requires a positive launch")
    d, _, shift, total = geometry(m, len(ops))
    t = 3*(m+1)
    tap = 48+104*t+shift
    edge = [(t+11, tap-1, 1), (t+12, tap, 1)]
    tags = [(d+78*i, 8+shift-39*i+2, 3) for i in range(len(ops)+1)]
    horizon = total+120
    alarms = [(j, -2, 4) for j in range(horizon+1)] if full else []
    row = encode(ops, m, b, through=horizon, register_only=not full)
    windows = sorted(edge+tags+alarms)
    mode, cells = sample(row, windows, backend, flip=(t+12, tap) if edit else None)
    v = dict(zip(windows, cells, strict=True))
    if "".join(v[key] for key in edge) != "10":
        raise AssertionError("missing promoted edge")
    state = 0 if b and not edit else 2
    trace = []
    for i, key in enumerate(tags):
        if v[key][::2] != ("01", "00", "10")[state]:
            raise AssertionError(("register", key, state, v[key]))
        trace.append(state)
        if i < len(ops):
            state = switch.OPS[ops[i]][state]
    first = next((j for j, a, w in alarms if v[j, a, w] == "0011"), None)
    if full and first != (total+16 if state == 0 else None):
        raise AssertionError(("alarm", first, state, total+16))
    return mode, tuple(trace), first


def check(word, m, *, edit=False, full=True, backend="auto"):
    ops = switch.build(commands(word))
    result = replay(ops, m, word.startswith("1"), edit=edit, full=full, backend=backend)
    expected = pair.reference("0"+word[1:] if edit else word)
    if expected != (result[1][-1] == 0):
        raise AssertionError(("source", word, expected))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10000100")
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--register-only", action="store_true")
    args = parser.parse_args()
    print(check(args.word, args.count, edit=args.edit, backend=args.backend,
                full=not args.register_only))
