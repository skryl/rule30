"""Selected moving Quiet contact, repeating packets and the fixed station.

The initializer samples only earlier commands. Its two preimage columns
stop before the complement is presented to the port. The dense detector
at site 73 receives no clock, tape or phase. All raw probes are taken on
one orbit per replay. The optional flip is a separate diagnostic.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import EAST, WEST, WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row, binary
from research.track.beacon.track_beacon import distance, walk
from research.watch_head_canal.solo.watch_head_canal_solo import PAD, geometry, install
from research.watch_head_canal.welcome.watch_head_canal_welcome import PLATE, detect


@dataclass(frozen=True)
class Appointment:
    command: int
    tick: int
    port: int
    shift: int
    armed: bool
    earlier: tuple
    row: Row
    due: int

    @property
    def head(self):
        return self.port + (1 if self.armed else 2)


def _clamp(row, tick):
    """One further ray ends high, by integrating two strict-past rays."""
    z, initial = row, 1
    for _ in range(tick):
        initial ^= (z | (z >> 1)) & 1
        z ^= (z >> 1) | (z >> 2)
    return (row << 1) | initial


@dataclass(frozen=True)
class Plan:
    command: int
    tick: int
    n: int
    armed: bool
    prior: tuple
    start: int
    rank: int


@lru_cache(maxsize=1)
def _last_rank():
    delta = walk(3, 1 << 21) ^ 3
    if not delta:
        raise ArithmeticError("tap outside the simulated band")
    return (delta & -delta).bit_length()-1


@lru_cache(maxsize=128)
def _pair(t):
    return walk(3, t)


def _date(t, k):
    # Exact for all rays at and above tap(k+1).
    return t if t < 8192 else t % (1 << (k+2))


def schedule(tape, rules, command, *, n=0, loss=lambda k: 0, enabled=True):
    """Prepare one address. No command at or after it is sampled here.

    With enabled=None the first two members of the triple qualify the
    third. Large prior ages use the proved tap period on the upper rays.
    """
    tape = binary(tape)
    if not 0 <= command <= 20 or n < 0 or not rules:
        raise ValueError("expected command 0..20, nonnegative displacement and rules")
    if enabled is None and command < 20:
        raise ValueError("the first triple requires command 20")
    rules = tuple(map(binary, rules))
    initial = age(0, tape)
    elapsed = missed = 0
    size, prior = len(tape), []
    for j in range(command+1):
        attempts = loss(j)
        if attempts < 0:
            raise ValueError("negative retry count")
        missed += attempts
        date = elapsed+(1 << j)+(missed << (j+2))
        if j == command:
            break
        a = distance(j+1)
        b = (_pair(_date(initial+date, j)) >> a) & 1
        prior.append((date, date-a, b))
        out = rules[j % len(rules)] if b else ""
        elapsed += ((1 if b else 3) << j)+(number(out) << (size+1))
        size += len(out)
    if enabled is None:
        enabled = bool(prior[-20][2] and prior[-10][2])
    rank = distance(command+1) if command < 20 else _last_rank()
    return Plan(command, date-1, n, enabled, tuple(prior), initial, rank)


def materialize(p):
    """Build the western preimage from two pins strictly before T."""
    t = p.tick
    port, due = geometry(t, p.n)
    start = _pair(_date(p.start, p.command))
    z = int(bits(start, p.rank+1), 2)
    suffix = z if p.armed else _clamp(z, t)
    shift = port-t+p.rank+int(not p.armed)
    return Appointment(p.command, t, port, shift, p.armed, p.prior,
                       install(suffix, t, p.n), due)


def prepare(tape, rules, command, **options):
    """Full physical installation. For large dates use schedule and handoff."""
    return materialize(schedule(tape, rules, command, **options))


def handoff(p, *, flip=False, backend="auto"):
    """A cut at the theorem's restored appointment row, not a full replay.

    Recover the natural suffix directly from the raw pair, then verify the
    actual next head and first Steer flight on a finite light cone.
    """
    if not p.armed and flip:
        raise ValueError("the live-port diagnostic requires an enabled appointment")
    suffix = bits(_pair(_date(p.start+p.tick, p.command)), p.rank+1)[::-1]
    if not p.armed:
        suffix = "1"+suffix
    west = strip(-320-116, 288)+bits(PAD, 32)
    x = Row(west+suffix, -320, WEST_TAIL)
    high = int(suffix[0]) ^ int(flip)
    lag, loc, mark = (5, -33, bits(EAST, 32)) if high else (136, -46, bits(WEST, 4))
    _, (head, wave) = sample(x, [(1, 1 if p.armed else 2, 1), (lag, loc-53, 53+len(mark))],
                             backend, flip=(0, 0) if flip else None)
    if wave != strip(-53, 53)+mark or bool(int(head) and p.armed) != (not high):
        raise AssertionError(("wrong gate output", head, wave))
    return int(head), "east" if high else "west"


@dataclass(frozen=True)
class Report:
    head: int
    enabled: bool
    first: int | None
    orientation: tuple | None
    packets: int
    period: int
    repeats: int
    backend: str


def train(rows, count):
    """Classify the repeated spatial or vertical 0110 on one moving strip."""
    def packet(j):
        bend = rows[j][3]+rows[j+1][2]+rows[j+2][1]+rows[j+3][1]
        if bend != "0110":
            return None
        across = rows[j] == "0110"
        down = bend[:3]+rows[j+3][0] == "0110"
        if across == down:
            raise AssertionError(("expected exactly one direction", j, rows))
        return "down" if down else "across"

    if count < 1 or len(rows) < 2*count+3:
        raise ValueError("need a full positive-length train window")
    choices = [(j, packet(j)) for j in (0, 1) if packet(j)]
    if not choices:
        return None
    if len(choices) != 1:
        raise AssertionError(("two phases", rows))
    j, orientation = choices[0]
    if any(packet(j+2*i) != orientation for i in range(count)):
        raise AssertionError(("incomplete train", rows))
    return j, orientation


def replay(a, *, repeats=2, flip=False, backend="auto"):
    """Scan 73 every tick and check the physical input and moving signals."""
    if repeats < 1:
        raise ValueError("at least one train required")
    if not a.armed and flip:
        raise ValueError("the live-port diagnostic requires an enabled appointment")
    k, t, j = a.command, a.tick, a.port
    period = 1 << (k+4)
    count = (k-6)//4+1 if k >= 6 else 0
    windows = [(s, 73, 1) for s in range(a.due+1)]
    windows += [(date, site+a.shift, 1) for date, site, _ in a.earlier]
    windows += [(t, j-32, 33), (t+1, a.head, 1)]
    strips = []
    if count:
        for r in range(repeats):
            part = [(t+1+r*period+u, a.head+r*period+u-2, 4)
                    for u in range(2*count+3)]
            windows.extend(part)
            strips.append(part)
    windows = sorted(set(windows))
    engine, data = sample(a.row, windows, backend, flip=(t, j) if flip else None)
    raw = dict(zip(windows, data))
    if any(int(raw[date, site+a.shift, 1]) != b for date, site, b in a.earlier):
        raise AssertionError("lost an earlier command")
    head = int(raw[t+1, a.head, 1])
    gate = (1-head) ^ int(flip) if a.armed else 1
    if raw[t, j-32, 33] != bits(PAD, 32)+str(gate):
        raise AssertionError("wrong predecessor at the gate")
    trace = "".join(raw[s, 73, 1] for s in range(a.due+1))
    hit = detect(trace)
    if hit != (a.due-299+47 if head and a.armed else None):
        raise AssertionError(("wrong stationary alarm", hit))
    if hit is None and any(c != PLATE[s % 137] for s, c in enumerate(trace)):
        raise AssertionError("quiet control disturbed the station")
    packets = [train([raw[q] for q in strip], count) for strip in strips]
    if count and (any(bool(p) != bool(head) for p in packets) or len(set(packets)) != 1):
        raise AssertionError(("lost phase or packet", head, packets))
    return Report(head, a.armed, hit, packets[0] if count else None,
                  count if head else 0, period, len(packets), engine)


def main():
    if not EXE.is_file():
        raise SystemExit("run make orbit_fast for the full literal replay")
    for last, enabled in (("1", True), ("1", False), ("0", True)):
        a = prepare("1", ("00000"+last, ""), 6, enabled=enabled)
        print("written", last, "appointment", (a.tick, a.port), replay(a))
        if enabled:
            print("single flip", replay(a, flip=True))


if __name__ == "__main__":
    main()
