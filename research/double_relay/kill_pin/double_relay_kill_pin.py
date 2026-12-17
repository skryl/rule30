"""A raw restart pin controlled by two independently generated FIFO digits."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.port.double_relay_port import PACKET, PERIOD, WRITE
from research.double_relay.port_admission.double_relay_port_admission import A, B, IDENTITY, LABELS, TARGET, _pack, _pair
from research.double_relay.port_column.double_relay_port_column import observe
from research.double_relay.port_fresh.double_relay_port_fresh import pins, start
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.double_tape_pent.pulse.double_tape_pent_pulse import OFFSET, alarms
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Program, binary

# Indexed by physical nonzero labels, in the order 01, 11, 10, 00.
DRAIN = ("01", None, "10", "00")


def logic(mask):
    """Opcode bit 2a+b selects whether the new round starts with pair 01."""
    if type(mask) is not int or mask not in range(16):
        raise ValueError("a Boolean opcode ranges from 0 to 15")
    return tuple("01" if (mask >> int(z, 2)) & 1 else None for z in LABELS[1:])


NAND = logic(7)


def _route(route):
    if len(route) != 4:
        raise ValueError("supply four destinations, ordered by labels 1 through 4")
    for z in route:
        if z is not None:
            _pair(z)
    return tuple(route)


def source(later, route=DRAIN):
    route = _route(route)
    r = len(binary(later))
    tail = []
    for i, z in enumerate(TARGET):
        new = route[_pack(z)-1]
        refill = "" if new is None else start(later, new)
        tail.append("" if i in (2, 3) else "0"*(5-i)+refill)
    return Program(("1", "0", "1", "0")+("",)*r+("1", A, B, "1")+tuple(tail))


def _flip(z):
    return str(1-int(z[0]))+z[1]


def _code(digits, i, z):
    if z is None:
        return 0
    if i < 6:
        t = z[::-1] if i >= 3 else z
        return _pack(_flip(t) if i in (0, 1, 4) else t)
    if i < 4*len(digits)+6:
        j, v = divmod(i-6, 4)
        if v == 1 and digits[j] == "1":
            return _pack(_flip(z))
        return _pack(z[::-1] if v == 3 else z)
    if i < 4*len(digits)+10:
        return _pack(z[::-1] if i == 4*len(digits)+8 else z)
    t = TARGET[i-4*len(digits)-10]
    return _pack("".join("1" if a == b else "0" for a, b in zip(t, z)))


def cycle(digits, route=DRAIN):
    """Each active slot is an injection. Only a completed round may become empty."""
    route = _route(route)
    width = 4*len(binary(digits))+16
    result = []
    for i in range(width):
        q = [0]*5
        for z in LABELS[1:]:
            y = route[_pack(z)-1] if i+1 == width else z
            q[_code(digits, i, z)] = _code(digits, (i+1) % width, y)
        result.append(tuple(q))
    return tuple(result)


def program(initial, later, count, route=DRAIN):
    _natural(count)
    if len(binary(initial)) != len(binary(later)):
        raise ValueError("both older words must have equal length")
    first, rest = cycle(initial, route), cycle(later, route)
    plan = (IDENTITY,)+first+rest*((count+len(rest)-1)//len(rest))
    return tuple(table(op) for op in plan[:count])


@lru_cache(maxsize=6)
def _tape(initial, later, count, route, backend):
    return tape(program(initial, later, count+1, route), backend)


def install(initial, later, pair, count, route=DRAIN, *, backend="auto"):
    _natural(count)
    _pair(pair)
    lower = _tape(initial, later, count, _route(route), backend)
    return Installation(pent_install(lower, _code(initial, 0, pair)), 10, count)


def intervention(initial, k, site):
    """Contact with a new round, final payload pin, or one of the two writes."""
    _natural(k)
    p = 4*len(binary(initial))+16
    if site == "contact":
        return PERIOD*p*(k+1)+659, -303
    if site == "last":
        return PERIOD*(p*(k+1)-1)+WRITE, -301
    if site in ("A", "B"):
        return PERIOD*(p*k+(2 if site == "A" else 5))+WRITE, -301
    raise ValueError("unknown intervention")


@dataclass(frozen=True)
class Trace:
    station: tuple[int, ...]
    written: tuple[int, ...]
    contact: tuple[int, ...]
    present: tuple[int, ...]
    high: tuple[int, ...]
    events: tuple[int, ...]
    edit: tuple[int, int] | None


def _sample(part, edit, backend):
    """Compare four samples on every tick and independently read the packet pins."""
    flips = () if edit is None else (edit,)
    station = tuple(part.labels(flips=flips, backend=backend))
    windows = [(PERIOD*i+t, j, w) for i in range(part.count)
               for t, j, w in ((659, -303, 4), (661, -301, 1), (663, -308, 8))]
    data = tuple(map(packed, sample(part.row, windows, backend, flips=flips)[1]))
    # The cone sampler reads before each edit. These two arrays give the row after it.
    contacts = tuple((x & 1) ^ (edit == (PERIOD*i+659, -303))
                     for i, x in enumerate(data[::3]))
    present = tuple((x >> 3) & 1 for x in data[::3])
    packets = tuple(x ^ (128 if edit == (PERIOD*i+663, -301) else 0)
                    for i, x in enumerate(data[2::3]))
    column = observe(part, flip=edit, backend=backend)
    return Trace(station, packets, contacts, present, data[1::3],
                 tuple(alarms(column.bits)), edit)


def _heads(trace, n, r):
    """All CTS heads of a complete unedited round, in order."""
    if not trace.present[n]:
        return [None]*(r+14)
    first = [pins(w)[0] for w in trace.written[n:n+4*r+16]]
    front = [1-first[0], first[1], first[3], first[4]]
    old = [first[4*j+6] ^ first[4*j+7] for j in range(r)]
    u = n+4*r+6
    return front+old+[trace.present[u], first[4*r+7], first[4*r+8],
                      trace.present[u+3]]+list(trace.high[u+4:u+10])


def verify(trace, initial, later, pair, route=DRAIN):
    """Check the recorded physical orbit. No observations affect initialization."""
    p = 4*len(initial)+16
    count = len(trace.written)
    first, rest = cycle(initial, route), cycle(later, route)
    if trace.station[0] != _code(initial, 0, pair):
        raise AssertionError("wrong station input")
    for i, q in enumerate(trace.station[1:]):
        prev = trace.station[i]
        op = IDENTITY if not i else (first if i <= p else rest)[(i-1) % p]
        normal = op[prev]
        contact = trace.edit == (PERIOD*i+659, -303)
        final = trace.edit == (PERIOD*i+663, -301)
        if contact and normal not in (0, 2):
            raise ValueError("contact changes require a zero or two output")
        if final and normal not in (1, 2):
            raise ValueError("a completed-packet change requires a one or two output")
        expected = 2-normal if contact else 3-normal if final else normal
        if q != expected or trace.written[i] != PACKET[q]:
            raise AssertionError("wrong physical return")
        if trace.present[i] != int(normal != 0) or trace.high[i] != int((normal if final else q) == 2):
            raise AssertionError("wrong natural raw contacts")
        if normal in (0, 2) and trace.contact[i] != int((normal if final else q) == 2):
            raise AssertionError("wrong control pin")
    if trace.events != tuple(PERIOD*i+OFFSET for i, q in enumerate(trace.station[1:]) if not q):
        raise AssertionError("unexpected column report")
    if trace.edit is None:
        # Frozen empty CTS configurations are padded with absent heads.
        steps = source(later, route).states(start(initial, pair), count)
        for n in range(0, count-p+1, p):
            heads = []
            for _ in range(len(initial)+14):
                _, word = next(steps, (0, ""))
                heads.append(int(word[0]) if word else None)
            if _heads(trace, n, len(initial)) != heads:
                raise AssertionError("physical report disagrees with the cyclic tag source")


def replay(initial, later, pair, count, route=DRAIN, *, flip=None, k=0, backend="auto"):
    part = install(initial, later, pair, count, route, backend=backend)
    edit = None if flip is None else intervention(initial, k, flip)
    if edit and edit[0] >= part.end:
        raise ValueError("edit outside the observed passes")
    result = _sample(part, edit, backend)
    verify(result, initial, later, pair, route)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", nargs="?", default="1")
    parser.add_argument("--later")
    parser.add_argument("--pair", choices=LABELS[1:], default="01")
    parser.add_argument("--flip", choices=("contact", "last", "A", "B"))
    parser.add_argument("--logic", type=int, choices=range(16))
    parser.add_argument("--round", type=int, default=0)
    args = parser.parse_args()
    m = args.later if args.later is not None else "0"*len(args.initial)
    n = (4*len(m)+16)*(args.round+1)
    routing = DRAIN if args.logic is None else logic(args.logic)
    result = replay(args.initial, m, args.pair, n+2, routing, flip=args.flip, k=args.round)
    print("Edit", result.edit)
    print("Last payload high", pins(result.written[n-1])[0])
    print("Contact at", PERIOD*n+659, result.contact[n])
    print("Next high pin", result.high[n])
    print("Station", result.station)
    print("Column alarm completions", result.events)
