"""Event-selected paired and four-instruction arithmetic stocks.

The same periodic left tail is used for every input of a given program.
A validation horizon only enters the replay functions. Loading does not
use a popcount, a depletion time, or a list of actual branches.
"""

from functools import cache

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

ALARM = format(1475, "012b")


def code(p, q=1):
    """Six equal-duration writes followed by one charge and release."""
    return (route.fan.PAD*2+route.fan.FAN[1]
            + "".join(route.GATE[c] for c in (1, p, 1, q, 1, 1))
            + pair.USE+pair.RELEASE)


@cache
def west(program):
    """A complete literal Q period with the six-tick startup phase."""
    pattern = "".join(code(a) for block in program for a in block+tuple(1-x for x in block))
    patch = pair.field(pattern*29, 23)
    assert len(patch) == 14666*len(program)*len(program[0])*29
    return patch[::-1]


def board(bits, program, *, fire=True):
    """Each program entry contains one or two bits followed by their complements."""
    bits = binary(bits)
    program = tuple(tuple(int(c) for c in binary(record)) for record in program)
    if not program or len(program[0]) not in (1, 2) or any(
            len(block) != len(program[0]) for block in program):
        raise ValueError("use a nonempty period of equal-sized one- or two-bit records")
    w = len(program[0])
    slots = "1"*(42*w*len(bits))+bits*(133*w)+"0"*(28*w*len(bits))
    east = pair.counter.board(slots, fire)
    return Row(east.data, -1, west(program), east.right)


def replay(bits, program, *, rounds=4, backend="auto", diagnostic=False):
    """Test every tick for the first event, then all assigned observations.

    An optional one-site causal diagnostic starts at the final high
    charge of the selected block's first half (pairs) or the NOR wire
    (quartets). No intervention occurs on the ordinary replay.
    """
    program = tuple(program)
    x = board(bits, program)
    width = len(program[0])
    address = 26*len(bits)+bits.count("1")
    through = 1025+14666*width*address
    engine, t = first(x, ALARM, through, backend, site=-480)
    if t != through:
        raise AssertionError(("first hit", t, through))
    base = t
    pos = -469
    probes = []
    for j in range(2*width*address):
        for dt, site in ((0, -469), (2737, -1366), (3310, -1556)):
            probes.append((1025+7333*j+dt, site, "0"))
    flip = None
    if diagnostic:
        required = ("1", "00")[width-1]
        if program[address % len(program)] != required:
            raise ValueError("diagnostic requires a high activated marker")
        flip = ((base, -469) if width == 1 else (base+10780, -4355))
    else:
        record = program[address % len(program)]
        if width == 1:
            other = str(1-int(record))
            probes += [(base+5390, -2412, other), (base+8700, -3499, other)]
        else:
            gate = str(int(record == "00"))
            probes += [(base+8127, -3309, gate), (base+10780, -4355, gate),
                       (base+14090, -5442, gate)]
    for i in range(rounds):
        record = tuple(int(b) for b in program[(address+i) % len(program)])
        for a in record+tuple(1-b for b in record):
            probes.append((t, pos-11, ALARM))
            if flip == (t, pos):
                a = 0
            probes += [(t+2737, pos-897, str(1-a)), (t+3310, pos-1087, str(a))]
            t += 5390+29*a
            pos -= 1943-29*a
    probes.sort()
    name, raw = sample(x, [(t, j, len(s)) for t, j, s in probes], backend, flip=flip)
    if engine != name:
        raise AssertionError((engine, name))
    for actual, (tick, site, expected) in zip(raw, probes):
        if expected != actual:
            raise AssertionError((tick, site, expected, actual))
    return engine, base, probes[-1][0], len(probes)
