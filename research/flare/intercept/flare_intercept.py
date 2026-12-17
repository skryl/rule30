"""Read the restricted (empty, 01) tag family on one moving Rule 30 probe."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

WEST = "".join(bit(58-i) for i in range(143))
EAST = "".join(bit(60+i) for i in range(143))
PERIOD = 572
STEP = 286
START = -265


def inputs(m):
    if m < 1:
        raise ValueError("at least one pair required")
    return "01"*m, "01"*m+"0"


def encode(word):
    m = len(binary(word))//2
    if word not in inputs(m):
        raise ValueError("expected copies of 01 and an optional final zero")
    # The exterior phases and the site are independent of the final bit.
    return Row(str(1-int(word[-1])), 21+STEP*(4*m+1), WEST, EAST)


@dataclass(frozen=True)
class Pin:
    tick: int
    site: int
    bit: int
    head: int


def follow(row, count, backend="auto"):
    """Get all geometrically possible probes, then use only the selected bits."""
    queries = [(PERIOD*j, START+STEP*r, 1)
               for j in range(count) for r in range(-j, j+1, 2)]
    name, cells = sample(row, queries, backend)
    lookup = dict(zip(queries, cells))
    x, trace = START, []
    for j in range(count):
        t = PERIOD*j
        b = int(lookup[t, x, 1])
        trace.append(Pin(t, x, b, b ^ (j & 1)))
        x += -STEP if b else STEP
    return name, trace


def clocks(row, through, backend="auto", *, flip=None):
    """Both alarm searches begin at zero and examine every ordinary tick."""
    flag = first(row, "00", through, backend, site=2, vertical=True, flip=flip)[1]
    lamp = first(row, "0011", through, backend, site=-2, flip=flip)[1]
    return flag, lamp


def replay(word, backend="auto"):
    row, m = encode(word), len(word)//2
    count = 4*m+2
    name, trace = follow(row, count, backend)
    through = PERIOD*count
    flag, lamp = clocks(row, through, backend)
    # Independent source check. Neither follow nor clocks uses this tape.
    tape = word
    turn = None
    empty = None
    for j, pin in enumerate(trace):
        if not tape:
            if pin.site != 21:
                raise AssertionError("unexpected empty port")
            empty = pin.tick
            break
        if pin.head != int(tape[0]):
            raise AssertionError((pin, tape))
        if pin.bit and turn is None:
            turn = pin
            if j != len(word) or tape != "01"*m:
                raise AssertionError("turn does not read the generated tape")
        tape = tape[1:] + ("01" if j % 2 and pin.head else "")
    if empty is not None:
        if turn is None or (flag, lamp) != (empty+39, empty+40):
            raise AssertionError("report date")
        veto = clocks(row, through, backend, flip=(turn.tick, turn.site))
        if veto[0] is not None:
            raise AssertionError("diagnostic failed")
    elif tape != word or (turn, flag, lamp) != (None, None, None):
        raise AssertionError("quiet replay")
    return name, turn, empty, flag, lamp


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("m", type=int, nargs="?", default=3)
    for w in inputs(args.parse_args().m):
        print(w, "backend, turn, empty, first 00, first 0011", replay(w))
