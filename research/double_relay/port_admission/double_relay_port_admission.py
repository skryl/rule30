"""Two independent cyclic tag writes wait behind an arbitrary older tail."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.port.double_relay_port import PACKET, PERIOD, observe
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import LABEL, install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import Program, binary
from research.two_feedback.five.two_feedback_five import PACKETS

A, B = "0", "0010"
LABELS = ("", "01", "11", "10", "00")
TARGET = ("00", "10", "01", "11", "01", "11")
IDENTITY = tuple(range(5))


def _pair(z):
    if len(binary(z)) != 2:
        raise ValueError("expected two admission bits")


def rotate(z):
    return z[1]+str(1-int(z[0]))


def waiting(z):
    return A*int(z[0])+B*int(z[1])


def source(r):
    """The program depends only on the number of older digits."""
    _natural(r)
    rules = tuple("" if i in (2, 3) else "0"*(5-i)+rotate(z)+"0"*r+"1"
                  for i, z in enumerate(TARGET))
    return Program((A, B)+("",)*r+("1",)+rules)


def _pack(z):
    return LABELS.index(z)


def _swap(z):
    return _pack(z[::-1])


def _emit(i, z):
    return 0 if z == TARGET[i] else _pack(z)


def _transfer(start, finish):
    """Map four distinct physical labels, sending the unused one to zero."""
    mapping = [0]*5
    for z in LABELS[1:]:
        mapping[start(z)] = finish(z)
    return tuple(mapping)


def cycle(digits):
    """Each older digit maps a to a XOR d, restores a, exposes b, restores a."""
    exchange = _transfer(_pack, _swap)
    maps = [exchange, exchange]
    for digit in binary(digits):
        def invert(z, d=int(digit)):
            return _pack(str(int(z[0]) ^ d)+z[1])
        mix = _transfer(_pack, invert)
        maps.extend((mix, mix, exchange, exchange))
    maps.append(_transfer(_pack, lambda z: _emit(0, z)))
    for i in range(6):
        maps.append(_transfer(lambda z: _emit(i, z),
                              lambda z: _pack(rotate(z)) if i == 5 else _emit(i+1, z)))
    return tuple(maps)


def program(digits, count):
    _natural(count)
    initial, later = cycle(digits), cycle("0"*len(digits))
    plan = (IDENTITY,)+initial+later*((count+len(later)-1)//len(later))
    return tuple(table(step) for step in plan[:count])


@lru_cache(maxsize=4)
def _tape(digits, count, backend):
    return tape(program(digits, count+1), backend)


def install(digits, count, pair="11", *, backend="auto"):
    _natural(count)
    _pair(pair)
    return Installation(pent_install(_tape(digits, count, backend), _pack(pair)), 10, count)


def point(digits, j, remove, k=0):
    """Zero-based packet index, after the two raw readings of older digit j."""
    _natural(j, k)
    r = len(binary(digits))
    if j >= r or remove not in ("A", "B"):
        raise ValueError("expected a valid older digit position and an A or B edit")
    return (4*r+9)*(4*k)+4*j+(4 if remove == "A" else 5)


def pulses(trace):
    return tuple(t for t, q in trace.events if q == 0)


def crossings(trace, r, k=0):
    """Decode the observed restored pins and the older digit at each crossing."""
    start = (4*r+9)*k+2
    bits = [PACKET[q] >> 7 for q in trace.station[1:]]
    if start+4*r > len(bits):
        raise ValueError("the requested round was not recorded in full")
    return tuple((bits[t+2], bits[t+3], bits[t] ^ bits[t+1]) for t in range(start, start+4*r, 4))


def _reference(digits, pair, count):
    """Only used for post-run comparison against the source and packet tables."""
    r = len(digits)
    steps = source(r).states(pair+digits+"1", count)
    turns = 4*r+9
    z = pair
    for k in range((count+turns-1)//turns):
        for i in range(turns):
            if k*turns+i >= count:
                return
            if i < 2:
                _, w = next(steps)
                q = _pack(z) if i == 0 else _swap(z)
                if w[0] != LABELS[q][0]:
                    raise AssertionError("source admissions disagree")
            elif i < 4*r+2:
                j, u = divmod(i-2, 4)
                if not u:
                    _, w = next(steps)
                if w != (digits if not k else "0"*r)[j:]+"1"+waiting(z):
                    raise AssertionError("a write overtook an older digit")
                if u == 1:
                    q = _pack(str(int(z[0]) ^ int(w[0]))+z[1])
                else:
                    q = _swap(z) if u == 3 else _pack(z)
            elif i == 4*r+2:
                _, w = next(steps)
                if w != "1"+waiting(z):
                    raise AssertionError("unretained write at the sentinel")
                q = _pack(z)
            else:
                _, w = next(steps)
                q = _emit(i-4*r-3, z)
                if (q == 0) != (w[0] == "1"):
                    raise AssertionError("payload high out of order")
            yield q
        z = rotate(z)


def replay(digits, count, pair="11", *, remove=None, j=0, k=0, backend="auto"):
    if remove is not None and pair != "11":
        raise ValueError("the diagnostic edit starts with both admissions high")
    pos = None if remove is None else point(digits, j, remove, k)
    part = install(digits, count, pair, backend=backend)
    obs = observe(part, None if pos is None else pos+1, backend=backend)
    # Program construction and the physical measurements are complete.
    expected = list(_reference(digits, pair, count))
    if pos is not None:
        changed = list(_reference(digits, "01" if remove == "A" else "10", count))
        expected[pos:] = changed[pos:]
    if obs.station != (_pack(pair), *expected):
        raise AssertionError("unexpected physical return")
    if obs.events != tuple((PERIOD*i+1118, q) for i, q in enumerate(expected)):
        raise AssertionError("spurious or missing fixed detector event")
    for i, q in enumerate(expected):
        if obs.entered[i] != PACKETS[LABEL[obs.station[i]]]:
            raise AssertionError("wrong input packet")
        if obs.written[i] != PACKET[q] ^ (128 if i == pos else 0):
            raise AssertionError("wrong freshly written packet")
        if q in (1, 2) and obs.pin[i] != q-1:
            raise AssertionError("wrong stationary control pin")
    return obs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("digits", help="the older tail D in abD1")
    parser.add_argument("--pair", default="11")
    parser.add_argument("--count", type=int)
    parser.add_argument("--remove", choices=("A", "B"))
    parser.add_argument("--index", type=int, default=0)
    args = parser.parse_args()
    count = 4*len(args.digits)+9 if args.count is None else args.count
    trace = replay(args.digits, count, args.pair, remove=args.remove, j=args.index)
    print("Station labels", trace.station)
    print("Written packets before any edit", trace.written)
    if count >= 4*len(args.digits)+2:
        print("Older crossings (a, b, d)", crossings(trace, len(args.digits)))
    print("High payload events", pulses(trace))
