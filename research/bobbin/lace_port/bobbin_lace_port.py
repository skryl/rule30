"""Uniform Duet projection of Bobbin Lace and its stationary report."""
from argparse import ArgumentParser

from research.bobbin.lace.bobbin_lace import TABLE, X, Y, block, candidate, code, load
from research.general.duet_clock.duet_clock import DT, replay

LOAD = {"0": "0022", "1": "1133"}
COMPARE = {"0": "0222", "1": "3032"}
ACCEPT = "1100"


def actions(a, b):
    """Only the b table and the preceding live register form the fourth head."""
    letters = block(a, b)
    printed = ''.join(X if c == '1' else '0' for c in letters)
    return [LOAD['0'], LOAD['0'], LOAD[a], COMPARE[b]] + [LOAD[c] for c in printed[4:]]


def script(left, right):
    letters = code(left, right)
    second = ''.join(Y if c == '0' else X for c in letters)
    maps = [LOAD[x] for x in load(left, right)+second]
    for a, b in zip(left, right):
        maps.extend(actions(a, b))
    maps.extend([LOAD['0']]*3)
    maps.extend(LOAD['0'] for c in letters if c == '1')
    return maps+[ACCEPT]


def due(commands):
    end = 150+DT*(commands+1)
    return end+30*(2*((end+2)//3)+2)+31


def states(maps, initial=0):
    state = initial
    for f in maps:
        state = int(f[state])
        yield state


def verify(left, right, raw=False):
    """Check the complete action sequence and direct Bobbin symbol pops."""
    maps = script(left, right)
    expected = list(states(maps))
    count = candidate(left, right)
    if len(expected) != count+1:
        raise AssertionError("incorrect action count")
    tape = load(left, right)
    end3 = 11*len(code(left, right))+1+4*code(left, right).count('1')
    stop = count if left == right else end3
    for k in range(stop):
        if not tape or int(tape[0]) != (expected[k] & 1):
            raise AssertionError(f"disagreement at command {k}")
        tape = tape[1:] + (TABLE[k % 5] if tape[0] == '1' else '')
    if (not tape) != (left == right) or expected[-1] != int(not tape):
        raise AssertionError("wrong final verdict")
    if raw:
        engine, log = replay(maps)
        if [s for *_, s in log[1:]] != expected:
            raise AssertionError("register mismatch")
    else:
        engine = "tables"
    return engine, stop, due(count) if not tape else None


def stationary(maps, backend="auto"):
    """Check every tick through the predicted report opportunity (expensive).

    Include the return rail in addition to the two-register circuit.
    Only materialize the backward light cone of the stationary test.
    """
    from research.general.duet_clock.duet_clock import DX, segments
    from research.general.orbits.orbits import first, rewind
    from research.general.rule30.rule30 import Row
    from research.watch.duet.watch_duet import BLOCK, commands, data, outward
    from research.watch.program.watch_program import WALL, plan

    def digits(seq):
        return seq.translate(bytes.maketrans(b"\0\1", b"01")).decode()

    t = 150+DT*len(maps)
    blocks = 2*((t+2)//3)+2
    end = t+30*blocks+31
    size = end+60+DX*len(maps)+12*blocks+1
    controls = digits(plan(commands(blocks-2, "")))
    row = rewind(controls, digits(WALL), size, backend)[::-1]
    row = (digits(outward(BLOCK, 12))*blocks + row)[:size]
    for head, pulses in reversed(list(segments(maps))):
        row = digits(head)+rewind(digits(pulses), row, size-len(head), backend)[::-1]
    patch = Row(row[::-1]+f"{data(0):b}"[::-1], -end)
    return first(patch, "01", end, backend)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('left')
    p.add_argument('right')
    p.add_argument('--raw', action='store_true',
                   help='expensive moving register replay through the final decision')
    p.add_argument('--station', action='store_true',
                   help='also replay every stationary tick (very expensive)')
    args = p.parse_args()
    print("engine, verified commands, predicted site-0 report",
          verify(args.left, args.right, args.raw))
    if args.station:
        print("stationary replay", stationary(script(args.left, args.right)))
