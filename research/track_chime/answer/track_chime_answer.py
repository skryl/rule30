"""A definitive two-symbol prediction on a restricted eight-rule program.

Physical priority and logical balance are deliberately kept separate.
They agree on array() and xor_test(). General pair streams may disagree.
"""

from argparse import ArgumentParser
from dataclasses import replace

from research.general.orbits.orbits import sample
from research.quick_library.steer_duet.quick_library_steer_duet import decode, flight
from research.general.rule30.rule30 import binary
from research.track_chime.pulse137.track_chime_pulse137 import sweep, tape as blank_tape


def array(bits):
    return [c+"0" for c in binary(bits)]+["11"]


def xor_test(n, a, b):
    if n < 0 or a not in "01" or b not in "01":
        raise ValueError("nonnegative slot and two binary digits required")
    return ["00"]*n+[a+b, "11"]


def tape(pairs):
    u = blank_tape("0"*len(pairs))
    cells = list(u.prefix)
    for i, p in enumerate(pairs):
        if p not in {"00", "01", "10", "11"}:
            raise ValueError("expected pairs of bits")
        cells[548*i+166] = p[0]
        cells[548*i+170] = "1" if p[1] == "0" else "0"
    return replace(u, prefix="".join(cells))


def logical(pairs):
    state = tape(pairs).sparse()
    seen = set()
    while state not in seen:
        if state[1] == 1:
            return True
        seen.add(state)
        state = sweep(*state)
    return False


def launch(i, pair, value):
    if value:
        tick, site = (35, 190) if pair[0] == "1" else (62, 180)
        mode = "fast"
    else:
        tick, site = (73, 181) if pair[1] == "1" else (62, 180)
        mode = "slow"
    return mode, tick+flight(mode, site+548*i)


def replay(pairs, edit=False, backend="auto"):
    """Read every AND and every raw station cell through the first answer."""
    first = next((i for i, p in enumerate(pairs) if p != "00"), None)
    if edit and first is None:
        raise ValueError("no active block")
    change = (7, 196+548*first) if edit else None
    horizon = 1300+2740*(len(pairs) if first is None else first)
    probes = [(7, 196+548*i, 1) for i in range(len(pairs))]
    reads = [(t, x, n) for t in range(horizon+1) for x, n in ((-137, 1), (-1, 8))]
    requests = sorted(reads+probes)
    east = max(t+x+w-1 for t, x, w in requests)
    engine, values = sample(tape(pairs).install(east), requests, backend, flip=change)
    cells = dict(zip(requests, values))
    gates = "".join(cells[u] for u in probes)
    if gates != "".join(str(int(p == "11")) for p in pairs):
        raise AssertionError("physical AND failed")
    output = None
    for t in range(horizon+1):
        mark = decode(cells[t, -137, 1], cells[t, -1, 8])
        if mark is not None:
            output = (mark, t)
            break
    predicted = None if first is None else launch(first, pairs[first], (gates[first] == "1") ^ edit)
    if output != predicted:
        raise AssertionError((pairs, edit, output, predicted))
    return engine, gates, output


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="0010")
    args = cli.parse_args()
    for program in [array(args.word)]+[xor_test(0, a, b) for a in "01" for b in "01"]:
        print(program, "terminal", logical(program), "raw", replay(program), "flip", replay(program, True))
