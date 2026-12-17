"""A stationary six-sample alarm after any finite nine-state computation."""
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.double_tape.overview.double_tape import _stock
from research.double_tape.remote.double_tape_remote import Board, WEST
from research.double_tape.remote_beat.double_tape_remote_beat import SHORT, SPATIAL
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row
from research.two.five_velocity.two_five_velocity import _load
from research.two.nine.two_nine import ACTIONS, KEYS, codes
from research.two.nine_pair.two_nine_pair import LABELS, keys

LOADER = (332238, 288470, 288470)
TIPS = (2699, 10817, 6786, 163080, 9294, 2690, 53290, 10112,
        10113, 53291, 2691, 9295, 163081, 6787, 10816, 2698)
BOTH_ZERO = 1 << LABELS[0]


def _preimage(key, mask):
    return sum(((mask >> s) & 1) << i for i, s in enumerate(ACTIONS[key]))


@lru_cache(maxsize=1)
def selectors():
    """Build all 512 decisions by prepending keys to a terminal command."""
    layers = [{(i if i < 8 else i+496): ((), i) for i in range(16)}]
    for n in range(1, 22):
        here = {}
        for k, group in enumerate(KEYS):
            if len(group) <= n:
                for m, (p, tip) in layers[n-len(group)].items():
                    here.setdefault(_preimage(k, m), ((k,)+p, tip))
        layers.append(here)
    top = layers[-1]
    for m in range(256):
        p, tip = top[m]
        top[511-m] = p, 15-tip
    return tuple(top[i] for i in range(512))


def selector(mask):
    """Low bit denotes acceptance of physical packet zero."""
    if type(mask) is not int or mask not in range(512):
        raise ValueError("expected a nine-bit mask")
    p, tip = selectors()[mask]
    return codes(p)+(TIPS[tip],)


def predicate(test):
    """Encode a predicate on the two logical trits in packet-label order."""
    return sum(bool(test(i % 3, i // 3)) << label for i, label in enumerate(LABELS))


def payload(x, y):
    if any(type(a) is not int or a not in range(3) for a in (x, y)):
        raise ValueError("expected two trits")
    return 4936+4*(x % 2)+32*(x//2)+128*(y % 2)+16*(y//2)


def _install(commands, tail, backend):
    """Undo the dense tape with a temporary east independent of the data."""
    state = 0
    for q in commands:
        state = evolve((state << 19) | q, 13)
    end = f"{state:0{19*len(commands)}b}"[::-1]
    return inverse(13*len(commands), tail+end, backend)


@lru_cache(maxsize=12)
def _common(commands, backend):
    t = 13*len(commands)
    m = 20+t//4
    cut = 10*t+715-101*(28+(35*t+100)//101)
    depth = -cut-t-156
    arm = _load(_stock(-depth-13, depth), backend)
    tape = _install(commands, arm, backend)
    if len(tape) != -cut+6*len(commands):
        raise AssertionError("wrong command tape size")
    return tape, cut+65+120*m, t, m


def board(program, x, y, mask=BOTH_ZERO, *, backend="auto"):
    """Install key numbers, input trits and an arbitrary terminal predicate."""
    bits = payload(x, y)
    commands = LOADER+codes(program)+selector(mask)
    prefix, start, t, m = _common(commands, backend)
    data = prefix+f"{bits:013b}"[::-1]
    return Board(Row(data, start, WEST), t, m)


def trits(instructions, x, y, mask=BOTH_ZERO, *, backend="auto"):
    """Install a list of (operation, select_y) pairs with no branch simulation."""
    return board((k for op, arg in instructions for k in keys(op, arg)), x, y,
                 mask, backend=backend)


if __name__ == "__main__":
    for x in (0, 1):
        machine = trits([("branch", False)], x, 0)
        print("input", (x, 0), "guard at tick", machine.duration, machine.result())
        print("first spatial", SPATIAL.scan(machine), "first temporal", SHORT.scan(machine))
