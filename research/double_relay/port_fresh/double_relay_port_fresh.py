"""Two independently written FIFO digits across an arbitrary older word."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.port.double_relay_port import PACKET, PERIOD, WRITE, observe
from research.double_relay.port_admission.double_relay_port_admission import (A, B, IDENTITY, LABELS, TARGET, _pack,
                                         _pair, cycle as admission_cycle,
                                         pulses, rotate, waiting)
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import LABEL, install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import Program, binary
from research.two_feedback.five.two_feedback_five import PACKETS


def rail(c):
    return c+str(1-int(c))


def start(initial, pair):
    _pair(pair)
    return rail(pair[0])+rail(pair[1])+binary(initial)+"1"


def source(later):
    """The source program depends only on the regenerated older word."""
    rules = tuple("" if i in (2, 3) else "0"*(5-i)+start(later, rotate(z))
                  for i, z in enumerate(TARGET))
    return Program(("1", "0", "1", "0")+("",)*len(later)+("1", A, B, "1")+rules)


def cycle(digits):
    """Transition maps independent of the two newly written bits."""
    exchange, _, invert = admission_cycle("1")[:3]
    crossing = admission_cycle(digits)[2:2+4*len(digits)]
    return (invert, invert, exchange)*2+crossing+(IDENTITY,)+admission_cycle("")


def program(initial, later, count):
    _natural(count)
    if len(binary(initial)) != len(binary(later)):
        raise ValueError("the two older words must have equal length")
    first, follow = cycle(initial), cycle(later)
    plan = (IDENTITY,)+first+follow*((count+len(follow)-1)//len(follow))
    return tuple(table(step) for step in plan[:count])


@lru_cache(maxsize=4)
def _tape(initial, later, count, backend):
    return tape(program(initial, later, count+1), backend)


def install(initial, later, count, pair="11", *, backend="auto"):
    """Only the initial station carries the live pair."""
    _natural(count)
    _pair(pair)
    lower = _tape(initial, later, count, backend)
    return Installation(pent_install(lower, _pack(pair)), 10, count)


def point(initial, flip, after=0, k=0):
    """Packet index after the chosen write or after reading an older prefix."""
    _natural(after, k)
    r = len(binary(initial))
    if after > r or flip not in ("A", "B"):
        raise ValueError("expected a valid prefix length and an A or B edit")
    offset = (5 if flip == "B" else 2) if not after else 4*after+4+(flip == "B")
    return (4*r+16)*(4*k)+offset


def pins(packet):
    """Read sites −301 and −304, respectively, from the raw eight-cell packet."""
    return (packet >> 7) & 1, (packet >> 4) & 1


def crossings(trace, r, k=0):
    """Show the two retained bits and the older bit at every completed crossing."""
    _natural(r, k)
    start = (4*r+16)*k+6
    if start+4*r > len(trace.written):
        raise ValueError("missing crossing data")
    # The crossing XOR precedes all allowed crossing interventions.
    # The stationary return verifies the two post-intervention digits.
    return tuple((*pins(PACKET[trace.station[n+4]])[::-1],
                  pins(trace.written[n])[0] ^ pins(trace.written[n+1])[0])
                 for n in range(start, start+4*r, 4))


def _round(states, old, pair):
    """Read the actual CTS words, including both deadlines for queue insertion."""
    a, b = pair
    w = [next(states)[1] for _ in range(len(old)+14)]
    front = rail(a)+rail(b)
    if w[0] != start(old, pair) or w[2] != rail(b)+old+"1"+a:
        raise AssertionError("wrong first FIFO insertion")
    if "".join(x[0] for x in w[:4]) != front:
        raise AssertionError("wrong dual rail")
    for x, y in ((a, b), (b, a)):
        yield _pack(x+y)
        yield _pack(rail(x)[1]+y)
        yield _pack(x+y)
    for j in range(len(old)):
        if w[j+4] != old[j:]+"1"+pair:
            raise AssertionError("a generated digit overtook an older bit")
        d = w[j+4][0]
        yield _pack(pair)
        yield _pack(str(int(a) ^ int(d))+b)
        yield _pack(pair)
        yield _pack(pair[::-1])
    r = len(old)
    if w[r+4:r+6] != ["1"+pair, pair+"1"] or w[r+6][0] != b:
        raise AssertionError("the two generated digits did not return")
    if w[r+7:r+9] != ["1"+waiting(pair), waiting(pair)+"1"]:
        raise AssertionError("a generated digit selected the wrong appendant")
    for z in (pair, pair, pair[::-1], pair):
        yield _pack(z)
    for x in w[r+8:]:
        yield 0 if x[0] == "1" else _pack(pair)


def _reference(initial, later, pair, count):
    """Run the source separately for comparison after physical measurements."""
    turns = 4*len(later)+16
    rounds = (count+turns-1)//turns
    states = source(later).states(start(initial, pair), rounds*(len(later)+14))
    for k in range(rounds):
        for i, q in enumerate(_round(states, later if k else initial, pair)):
            if k*turns+i >= count:
                return
            yield q
        pair = rotate(pair)


def replay(initial, later, count, pair="11", *, flip=None, after=0, k=0, backend="auto"):
    if flip is not None and pair != "11":
        raise ValueError("a single post-write edit starts from pair 11")
    pos = None if flip is None else point(initial, flip, after, k)
    part = install(initial, later, count, pair, backend=backend)
    obs = observe(part, None if pos is None else pos+1, backend=backend)
    # These comparisons neither prepare the commands nor control the evolution.
    expected = list(_reference(initial, later, pair, count))
    if pos is not None:
        changed = list(_reference(initial, later, "01" if flip == "A" else "10", count))
        expected[pos:] = changed[pos:]
    if obs.station != (_pack(pair), *expected):
        raise AssertionError("unexpected return to the station")
    if obs.events != tuple((PERIOD*i+1118, q) for i, q in enumerate(expected)):
        raise AssertionError("wrong all-tick detector stream")
    for i, q in enumerate(expected):
        if obs.entered[i] != PACKETS[LABEL[obs.station[i]]]:
            raise AssertionError("wrong input packet")
        packet = obs.written[i] ^ (128 if pos == i else 0)
        if packet != PACKET[q] or (q and pins(packet) != tuple(map(int, LABELS[q]))):
            raise AssertionError("wrong physical write")
        if q in (1, 2) and obs.pin[i] != q-1:
            raise AssertionError("wrong station pin")
    return obs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", nargs="?", default="1")
    parser.add_argument("--later")
    parser.add_argument("--pair", choices=LABELS[1:], default="11")
    parser.add_argument("--flip", choices=("A", "B"))
    parser.add_argument("--after", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=1)
    args = parser.parse_args()
    r = len(args.initial)
    m = args.later if args.later is not None else "0"*r
    trace = replay(args.initial, m, args.rounds*(4*r+16), args.pair,
                   flip=args.flip, after=args.after)
    if args.flip is not None:
        print("Flip at", PERIOD*point(args.initial, args.flip, args.after)+WRITE, -301)
    print("Station labels", trace.station)
    for k in range(args.rounds):
        print("Crossings in round", k, crossings(trace, r, k))
    print("Payload highs", pulses(trace))
