"""A stationary FIFO round whose two live writes control a later command."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_relay.kill_pin.double_relay_kill_pin import _code, cycle, logic, source
from research.double_relay.port_admission.double_relay_port_admission import IDENTITY, LABELS, _pair
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import (ENCODE, EXPAND, RELEASE, Loop, _dense, _stock,
                              install as pent_install, table, tape)
from research.double_tape_pent.flash.double_tape_pent_flash import Installation, detector
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import CODES
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import binary
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.watch_head.fork.watch_head_fork import undo

PERIOD = 7807
COST = 27
SITE = -5006
FLASH = 1339
PAD = (136046, 140453)*6 + (140453,)*5
WORDS = tuple(PACKETS[u] for u in ENCODE)


def _prepend(target, width, ticks, bits, backend):
    high = f"{evolve(bits, ticks):0{width}b}"[::-1]
    return undo(ticks, target+high, "0", backend)


def spur(target, backend="auto"):
    """Compile the eight-tick connection and the two six-tick copies."""
    for _ in range(2):
        target = _prepend(target, 8, 6, 55, backend)
    full = _prepend(target, 12, 8, 598, backend)
    # Advance to the normal table's packet boundary, leaving its nine-cell
    # overlap with the spur implicit. The first three cells are additional.
    return f"{evolve(packed(full), 4):0{len(full)}b}"[::-1][:len(target)+3]


@dataclass(frozen=True)
class Meet:
    """A five-state test, a collision with one digit and two output addresses."""

    test: tuple[int, ...]
    gap: int
    digit: int
    goal: tuple[int, int]

    def __post_init__(self):
        _natural(self.gap)
        if len(self.test) != 5 or any(v not in (0, 1) for v in self.test):
            raise ValueError("five test bits required")
        if self.digit not in (0, 1):
            raise ValueError("expected a pending digit")
        if len(self.goal) != 2 or any(v not in range(5) for v in self.goal):
            raise ValueError("expected two output labels in 0 through 4")

    @property
    def period(self):
        return 7708+11*self.gap

    def load(self, target="", backend="auto"):
        k = self.gap
        drift = 557+k
        outputs = tuple(ENCODE[self.goal[u == 3]] for u in range(5))
        commands = tuple(codes(compile_map(outputs)))
        edge, data = _stock(drift)
        data += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            data = undo(808+10*drift, target, edge, backend)+data
        controls = _dense(CODES+commands+EXPAND, data, backend)
        # The top bit of command 123171 is supplied by the actual collision.
        d = str(int(self.digit))
        raw = undo(1, controls[:-1], d, backend)+d+"0"
        gap = (undo(k, raw, "0", backend) if k else raw)+"0"*(2*k)
        first = table(2*x for x in self.test)
        whole = _dense(RELEASE+first.commands, spur(gap, backend), backend)
        if len(whole) != len(target)+self.period:
            raise AssertionError("unbalanced rewritten pass")
        return whole


def normal(op):
    return Loop(table(op).commands+PAD)


def _mode(mask, digit):
    logic(mask)
    if digit not in (0, 1):
        raise ValueError("expected a pending digit")
    return mask ^ (15 if digit else 0)


def program(later, mask=7, digit=0):
    """The source tag rules for the same test and pending digit."""
    return source(later, logic(_mode(mask, digit)))


def jobs(initial, later, count, mask=7, digit=0):
    _natural(count)
    if len(binary(initial)) != len(binary(later)):
        raise ValueError("both older words must have the same length")
    route = logic(_mode(mask, digit))
    # The final payload position maps the four pairs to their usual labels.
    # A depleted input must keep giving zero after the XOR.
    inspect = (digit,)+tuple((mask >> int(z, 2)) & 1 for z in LABELS[1:])
    close = Meet(inspect, 9, digit, (0, 2))

    def turns(digits):
        return tuple(map(normal, cycle(digits, route)[:-1]))+(close,)

    first, rest = turns(initial), turns(later)
    script = (normal(IDENTITY),)+first+rest*((count+len(rest)-1)//len(rest))
    return script[:count]


@lru_cache(maxsize=6)
def _tape(initial, later, count, mask, digit, backend):
    return tape(jobs(initial, later, count, mask, digit), backend)


def install(initial, later, pair, count, mask=7, digit=0, *, backend="auto"):
    _natural(count)
    _pair(pair)
    # A spare pass supplies the finite observation horizon's western cone.
    lower = _tape(initial, later, count+1, mask, digit, backend)
    return Installation(pent_install(lower, _code(initial, 0, pair)), COST, count)


def intervention(initial, k, site):
    _natural(k)
    width = 4*len(binary(initial))+16
    if site in ("A", "B"):
        return PERIOD*(width*k+(2 if site == "A" else 5))+663, -301
    if site == "contact":
        return PERIOD*width*(k+1)+659, -303
    if site == "command":
        return PERIOD*width*(k+1)+689, -321
    raise ValueError("unknown intervention")


@dataclass(frozen=True)
class Command:
    index: int
    contact: int
    digit: int
    word: int
    issued: int
    returned: int


@dataclass(frozen=True)
class Trace:
    station: tuple[int, ...]
    packets: tuple[int, ...]
    writes: tuple[int | None, ...]
    commands: tuple[Command, ...]
    reports: tuple[int, ...]
    edit: tuple[int, int] | None


def _read_contact(i, words, edit):
    t = PERIOD*i
    contact, bridge, wide, near, command, packet = (next(words) for _ in range(6))
    if contact[:12] != "011010100100" or contact[-1] != "1":
        raise AssertionError("unexpected contact context")
    bit = int(contact[12]) ^ (edit == (t+659, -303))
    d = int(wide[0])
    if (bridge != f"{bit}1" or wide != str(d)+"0"*19+f"{bit}1" or
            near != f"{d}0{bit}1" or packed(command) != CODES[0]+((d ^ bit) << 18)):
        raise AssertionError("unexpected transfer or collision")
    word = packed(command) ^ ((edit == (t+689, -321)) << 18)
    issued = PACKETS.index(packed(packet))
    if issued != 2+(word >> 18):
        raise AssertionError("command failed to launch its selected packet")
    return Command(i, bit, d, word, issued, 2*(word >> 18))


def replay(initial, later, pair, count, mask=7, digit=0, *, flip=None, k=0,
           every_tick=False, backend="auto"):
    """Measure the raw writes, command path, packets, station and detector.

    The default reads the full detector at each proved report timestamp.
    With every_tick=True, independently compare all five words at every tick.
    """
    ins = install(initial, later, pair, count, mask, digit, backend=backend)
    _natural(k)
    edit = None if flip is None else intervention(initial, k, flip)
    if edit and edit[0] >= ins.end:
        raise ValueError("intervention lies outside this run")
    changes = () if edit is None else (edit,)
    labels = tuple(ins.labels(flips=changes, backend=backend))
    width = 4*len(initial)+16
    windows = []
    for i in range(count):
        t = PERIOD*i
        if i and i % width == 0:
            windows.extend(((t+659, -315, 14), (t+667, -307, 2),
                            (t+679, -331, 22), (t+688, -322, 4),
                            (t+689, -339, 19), (t+754, -350, 8)))
        else:
            windows.append((t+663, -301, 1))
        windows.extend(((t+884, -410, 8), (t+FLASH, SITE, 4450)))
    words = iter(sample(ins.row, windows, backend, flips=changes)[1]) if count else iter(())
    packets, writes, commands, hits = [], [], [], []
    for i in range(count):
        t = PERIOD*i
        if i and i % width == 0:
            commands.append(_read_contact(i, words, edit))
            writes.append(None)
            if commands[-1].returned != labels[i+1]:
                raise AssertionError("rewritten command did not return to the station")
        else:
            writes.append(int(next(words)) ^ (edit == (t+663, -301)))
        packet = packed(next(words))
        q = WORDS.index(packet)
        packets.append(packet)
        if writes[-1] is not None and writes[-1] != (packet >> 7):
            raise AssertionError("early and completed packets disagree")
        if labels[i+1] != q or not next(words).startswith(detector(q)):
            raise AssertionError("packet, detector and station disagree")
        hits.append((t+FLASH, q))
    if every_tick and list(ins.events(ins.end, flips=changes)) != hits:
        raise AssertionError("unexpected report between packet readings")
    return Trace(labels, tuple(packets), tuple(writes), tuple(commands),
                 tuple(t for t, q in hits if q == 0), edit)


def heads(initial, trace, k=0):
    """Read the source heads from only sites −408, −407, −403 of each packet."""
    _natural(k)
    n = len(binary(initial))
    width = 4*n+16
    packets = trace.packets[k*width:(k+1)*width]
    if len(packets) < width:
        raise ValueError("not enough packets for this round")
    raw = tuple(w >> 7 for w in packets)
    live = tuple(int((w & 8) == 0 or (w & 4) != 0) for w in packets)
    high = tuple(a & int((w & 4) == 0) for a, w in zip(raw, packets))
    if not live[0]:
        return (None,)*(n+14)
    older = tuple(raw[4*j+6] ^ raw[4*j+7] for j in range(n))
    return ((1-raw[0], raw[1], raw[3], raw[4])+older+
            (live[4*n+6], raw[4*n+7], raw[4*n+8], live[4*n+9])+high[4*n+10:])


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("initial")
    arg.add_argument("--later")
    arg.add_argument("--pair", default="11")
    arg.add_argument("--mask", default=7, type=int)
    arg.add_argument("--digit", default=0, type=int)
    arg.add_argument("--flip", choices=("A", "B", "contact", "command"))
    arg.add_argument("--round", default=0, type=int)
    arg.add_argument("--every-tick", action="store_true")
    a = arg.parse_args()
    later = a.later if a.later is not None else "0"*len(a.initial)
    n = (4*len(a.initial)+16)*(a.round+1)+2
    trace = replay(a.initial, later, a.pair, n, a.mask, a.digit,
                   flip=a.flip, k=a.round, every_tick=a.every_tick)
    print("First writes", trace.writes[2], trace.writes[5])
    print("Edit", trace.edit)
    for item in trace.commands:
        print(item)
    print("Empty reports", trace.reports)
