"""Eight-rule NAND, overlapping command intervals and native heartbeat replay."""
from itertools import product

from research.copper.chant.copper_chant import PLATE, age, signals
from research.copper.quartet.copper_quartet import calibration
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import Machine, encode
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row


def emit(p, q, b):
    if p:
        return ("10" if b else "0") if q else ""
    return str(b) if q == b else ""


MACHINE = Machine(lambda p, b: 1, emit)


def tape(h, x, y):
    return encode("".join(b*(1 << h) for b in f"{x}1{y}00"))


def command(h, n):
    return 200*((1 << h)-1)+388+240*n


def geometric(width):
    return ((1 << (8*width))-1)//255


def settings(f, k, r, s, w):
    """A fixed reference f, two ranks and one odd multiplier."""
    if w % 2 != 1:
        raise ValueError("expected odd weight")
    origin, speed = calibration(lambda t: f(w*t) ^ 1, k, r, s)
    return w*(origin+speed*((1 << r)+(1 << s))), speed*((4 << k)-1)


def replay(h, n, x, y):
    k = command(h, n)
    u = tape(h, x, y)
    j = 200*((1 << h)-1)
    states = list(MACHINE.program.states(u, k+240))
    if states[j] != (0, tape(0, x, y)):
        raise AssertionError("halving")
    marks = tuple(signals(t[0] for _, t in states))
    high = int(not (x and y))
    if high:
        if states[j+248] != (0, encode("0")):
            raise AssertionError("singleton")
        if tuple(i for i in marks if i >= j+268) != tuple(range(j+268, k+241, 40)):
            raise AssertionError("triple sequence")
        if states[k] != states[k+40] or states[k] != (4, encode("0")):
            raise AssertionError("active period")
    elif marks or states[k] != states[k+48] or states[k] != (4, encode("10")):
        raise AssertionError("quiet period")

    # Check the two extreme schedule bounds. Any odd rate >=3 works here.
    def start(offset):
        return age(k+offset, states[k+offset][1])-age(0, u)
    if not start(0) < (131591 << k) < (131593 << k) <= start(1):
        raise AssertionError("overlap")
    offset = 14 if high else 1
    if not start(offset) < 259*(131591 << k) < 259*(131593 << k)+331 < start(offset+1):
        raise AssertionError("receipt")
    return int(states[k][1][0]), sum(i < k for i in marks)


def heartbeat(links, high, tail="0", backend="auto"):
    """Evolve an intact short plate from contact, sampling site zero every tick."""
    row = Row(f"{PLATE | high << 31:032b}"[::-1], 41*links+1, wall(3), tail)
    due = 73+129*links
    mode, bits = sample(row, [(i, 0, 2) for i in range(due+25)], backend)
    first = next((i for i, b in enumerate(bits) if b == "01"), None)
    broken = next((i for i in range(13, len(bits)) if bits[i][0] != bits[i-13][0]), None)
    return mode, first, broken


if __name__ == "__main__":
    for x, y in product((0, 1), repeat=2):
        bit, earlier = replay(2, 1, x, y)
        print(x, y, "head", bit, "earlier triples", earlier, "short plate", heartbeat(5, bit))
