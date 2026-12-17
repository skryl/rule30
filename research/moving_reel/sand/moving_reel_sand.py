"""A three-one Track register coupled to the Spark returning field."""

from argparse import ArgumentParser

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import track
from research.moving_reel.spark.moving_reel_spark import encode
from research.general.orbits.orbits import cone, first, sample
from research.general.rule30.rule30 import Row, binary


P = "00110100"
DEVICE = track(P)


def padding(bits):
    left, right = 1, 8
    for b in reversed(binary(bits)):
        left = 4*left-2*int(b)
        right = 4*right+2*int(b)
    return left, right


def tape(bits, active):
    left, right = padding(bits)
    return "0"*left + (P+"0" if active else "0"+P) + "0"*right


def source(bits, *, literal=False):
    """Expand Track sweeps, optionally replaying every ordinary tag command."""
    advance = DEVICE.replay if literal else DEVICE.turn
    active = 0
    state = (0, tape(bits, active))
    for n, b in enumerate(bits):
        if state != (0, tape(bits[n:], active)):
            raise AssertionError("wrong marker")
        state = advance(*advance(*state))
        if active and b == "1":
            if not state[1] or "1" in state[1]:
                raise AssertionError("failed to erase")
            while state[1]:
                state = advance(*state)
            return n
        active |= int(b)
    if state != (0, tape("", active)):
        raise AssertionError("wrong final marker")
    state = advance(*advance(*state))
    if state != (1, "01000") or advance(*advance(*state)) != state:
        raise AssertionError("missing live cycle")
    return None


def code(bits, backend="auto"):
    row = encode(bits, full=True)
    start = row.start-457
    data = sample(row, [(457, start, 6-start)], backend)[1][0]
    def wall(j, d):
        return "".join(str(bit(12+39*457+j+d*k)) for k in range(143))
    return Row(data, start, wall(start-1, -1), wall(6, 1))


def replay(bits, backend="auto", *, complete=True):
    row = code(bits, backend)
    name, hit = first(row, "0011", 143*len(bits)+143, backend, site=-2)
    width = 6-row.start if complete else 143*len(bits)+1
    frames = [(143*k+d, 6-width if not d else 6, width+4 if not d else 1)
              for k in range(len(bits)+1) for d in (0, 11)]
    states = sample(row, frames, backend)[1]
    active, expected = 0, None
    for n, b in enumerate(bits+"0"):
        z, carry = states[2*n:2*n+2]
        if int(z[-1]) != active or z[-5] != b or int(carry) != (active & int(b)):
            raise AssertionError("wrong stationary contact")
        if complete:
            suffix = code(bits[n:], backend)
            if z[:-4] != cone(suffix, 6-width, 6):
                raise AssertionError("wrong residual field")
        if carry == "1":
            expected = 143*n+20
            break
        active |= int(b)
    if hit != expected:
        raise AssertionError("wrong stationary report")
    return name, hit


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--literal", action="store_true", help="also expand the exponential source tape")
    parser.add_argument("--pins", action="store_true", help="skip the full residual field check")
    args = parser.parse_args()
    backend, report = replay(args.bits, args.backend, complete=not args.pins)
    if args.literal:
        k = source(args.bits, literal=True)
        if report != (None if k is None else 143*k+20):
            raise AssertionError("tag replay disagrees with Rule 30")
    print(backend, "source bits", 8*(9+9*4**len(args.bits)), "first report", report)
