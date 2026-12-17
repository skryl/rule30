"""Two successive FIFO writes, a live increment and stationary restart."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_relay.kill_pin.double_relay_kill_pin import _code, _route, cycle
from research.double_relay.kill_pin_ring.double_relay_kill_pin_ring import COST, FLASH, PERIOD, SITE, WORDS, _prepend, normal
from research.double_relay.port_admission.double_relay_port_admission import IDENTITY, LABELS, _pack, _pair
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import ENCODE, EXPAND, RELEASE, _dense, _stock, install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation, detector
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import binary
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.watch_head.fork.watch_head_fork import undo

PHASE = {"00": 2, "10": 4, "01": 0, "11": 3}
ISSUED = {"00": 1, "10": 3, "01": 2, "11": 4}
DECODE = ("00", "00", "01", "10", "11")
RECEIVE = (23793, 461457, 140453, 140453, 140453)
STEPS = ((6, 5, 16), (6, 5, 16), (20, 11, 296), (6, 5, 39))
# The separate one-output receiver uses the index a + 2*b.
GATES = (213, 871, 424, 359, 1019, 3004, 1073, 1295,
         1294, 1072, 3005, 1018, 358, 425, 870, 212)


def update(pair):
    """Increment, with the first (western) bit least significant."""
    _pair(pair)
    a, b = map(int, pair)
    return f"{1-a}{b ^ a}"


def previous(pair):
    _pair(pair)
    a, b = map(int, pair)
    return f"{1-a}{b ^ (1-a)}"


# Ordered by the four nonzero physical labels: 01, 11, 10, 00.
COUNT = tuple(update(z) for z in LABELS[1:])


@dataclass(frozen=True)
class Dual:
    route: tuple[str | None, ...] = COUNT

    def __post_init__(self):
        object.__setattr__(self, "route", _route(self.route))

    @property
    def period(self):
        return PERIOD

    def choose(self, q):
        if q not in range(5):
            raise ValueError("expected a station label from 0 through 4")
        if q:
            return LABELS[q]
        return next((z for z in ("00", "10", "01") if self.route[_pack(z)-1] is None), "11")

    def destination(self, written):
        return _code("", 0, self.route[_pack(previous(written))-1])

    def load(self, target="", backend="auto"):
        first = table(PHASE[self.choose(q)] for q in range(5))
        outputs = tuple(ENCODE[self.destination(z)] for z in DECODE)
        second = tuple(codes(compile_map(outputs)))
        edge, data = _stock(566)
        data += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            data = undo(808+10*566, target, edge, backend)+data
        lower = _dense(RECEIVE+second+EXPAND, data, backend)
        for width, ticks, bits in reversed(STEPS):
            lower = _prepend(lower, width, ticks, bits, backend)
        whole = _dense(RELEASE+first.commands, lower, backend)
        if len(whole) != len(target)+PERIOD:
            raise AssertionError("unbalanced dual pass")
        return whole


def jobs(initial, later, count, route=COUNT):
    """Compile an input-independent stream prefix for any restart table."""
    _natural(count)
    if len(binary(initial)) != len(binary(later)):
        raise ValueError("older words must have equal lengths")
    close = Dual(route)

    def turns(digits):
        return tuple(map(normal, cycle(digits, close.route)[:-1]))+(close,)

    first, rest = turns(initial), turns(later)
    program = (normal(IDENTITY),)+first+rest*((count+len(rest)-1)//len(rest))
    return program[:count]


@lru_cache(maxsize=6)
def _tape(initial, later, count, route, backend):
    return tape(jobs(initial, later, count, route), backend)


def install(initial, later, pair, count, route=COUNT, *, backend="auto"):
    _natural(count)
    _pair(pair)
    # The extra slot covers both the last return and every detector window.
    lower = _tape(initial, later, count+1, _route(route), backend)
    return Installation(pent_install(lower, _code(initial, 0, pair)), COST, count)


def intervention(initial, k, site):
    _natural(k)
    n = 4*len(binary(initial))+16
    if site in ("A", "B"):
        return PERIOD*(n*k+(2 if site == "A" else 5))+659, -301
    if site in ("a", "b"):
        return PERIOD*n*(k+1)+673, -310+(site == "b")
    if site in ("u", "v"):
        return PERIOD*n*(k+1)+689, -320+(site == "v")
    raise ValueError("expected A, B, a, b, u or v")


@dataclass(frozen=True)
class Cut:
    index: int
    old: str
    new: str
    issued: int
    returned: int


@dataclass(frozen=True)
class Trace:
    station: tuple[int, ...]
    packets: tuple[int, ...]
    writes: tuple[int | None, ...]
    cuts: tuple[Cut, ...]
    reports: tuple[int, ...]
    edits: tuple[tuple[int, int], ...]


def _adjusted(word, changes, time, left):
    # orbits.sample records a time slice just before the optional changes.
    return "".join(str(int(v) ^ (changes.count((time, left+i)) % 2))
                   for i, v in enumerate(word))


def _cut(i, job, words, changes, incoming):
    t = PERIOD*i
    old, new, out = (next(words) for _ in range(3))
    if packed(old[:26]) != 18964 or old[26:] != job.choose(incoming)+"1":
        raise AssertionError("incorrect guarded input or increment word")
    a = _adjusted(old[26:28], changes, t+673, -310)
    if new != update(a)+"1":
        raise AssertionError("the guarded input did not increment")
    b = _adjusted(new[:2], changes, t+689, -320)
    q = PACKETS.index(packed(out))
    if q != ISSUED[b]:
        raise AssertionError("incorrect pair packet")
    return Cut(i, a, b, q, job.destination(b))


def replay(initial, later, pair, count, route=COUNT, *, edits=(),
           every_tick=False, backend="auto"):
    """Run the ordinary rule with optional (round, pin) causal interventions."""
    close = Dual(route)
    ins = install(initial, later, pair, count, close.route, backend=backend)
    changes = tuple(intervention(initial, k, site) for k, site in edits)
    if any(t >= ins.end for t, _ in changes):
        raise ValueError("edit outside the observation horizon")
    labels = tuple(ins.labels(flips=changes, backend=backend))
    width = 4*len(initial)+16
    windows = []
    for i in range(count):
        t = PERIOD*i
        if i and i % width == 0:
            windows.extend(((t+673, -336, 29), (t+689, -320, 3), (t+754, -350, 8)))
        else:
            windows.append((t+663, -301, 1))
        windows.extend(((t+884, -410, 8), (t+FLASH, SITE, 4450)))
    words = iter(sample(ins.row, windows, backend, flips=changes)[1]) if count else iter(())
    packets, writes, cuts, hits = [], [], [], []
    for i in range(count):
        if i and i % width == 0:
            cut = _cut(i, close, words, changes, labels[i])
            cuts.append(cut)
            writes.append(None)
            if labels[i+1] != cut.returned:
                raise AssertionError("wrong destination after a pair write")
        else:
            writes.append(int(next(words)))
        packet = packed(next(words))
        q = WORDS.index(packet)
        if writes[-1] is not None and writes[-1] != packet >> 7:
            raise AssertionError("early and late write disagree")
        if labels[i+1] != q or not next(words).startswith(detector(q)):
            raise AssertionError("packet, detector and return disagree")
        packets.append(packet)
        hits.append((PERIOD*i+FLASH, q))
    if every_tick and list(ins.events(ins.end, flips=changes)) != hits:
        raise AssertionError("unexpected report between packets")
    return Trace(labels, tuple(packets), tuple(writes), tuple(cuts),
                 tuple(t for t, q in hits if q == 0), changes)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("initial")
    p.add_argument("--later")
    p.add_argument("--pair", default="00")
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--flip", choices=tuple("ABabuv"), action="append", default=[])
    p.add_argument("--every-tick", action="store_true")
    a = p.parse_args()
    _natural(a.rounds)
    later = a.later if a.later is not None else "0"*len(a.initial)
    width = 4*len(a.initial)+16
    trace = replay(a.initial, later, a.pair, width*a.rounds+6,
                   edits=((0, site) for site in a.flip), every_tick=a.every_tick)
    for k, cut in enumerate(trace.cuts):
        print("Writes", trace.writes[width*k+2], trace.writes[width*k+5], cut)
    print("Next writes", trace.writes[-4], trace.writes[-1])
    print("Empty reports", trace.reports)
