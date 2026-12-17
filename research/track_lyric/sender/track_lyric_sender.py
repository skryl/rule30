"""One external age register, one moving Rule 30 read and a 14-slot filter.

The edge clock is exact by a four-step recurrence. Computing a requested
slot does not create the two raw pickups. --startup checks the first open
slot by full Rule 30 evolution, independently of those requests.
"""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.forward_loom.b75_meter.forward_loom_b75_meter import UNIT
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import VERTICAL
from research.general.orbits.orbits import sample
from research.penta_toll.station.penta_toll_station import PACKETS, bits
from research.general.rule30.rule30 import Row, binary
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def patch(tape, extra=""):
    """Eastern word starting at 8. The first 0b pair starts at site 12."""
    pairs = "".join("0"+bit for bit in binary(tape))
    return "0000" + pairs + "1" + binary(extra) + "0001"


def install(tape, extra="", west=""):
    return Row(west+bits(PACKETS[1], 8)+patch(tape, extra), -len(west))


def boot(row):
    """Read the tape once and locate the rightmost four-cell oscillator."""
    if row.right != "0":
        raise ValueError("need a blank right tail")
    b = row.start+row.data.rfind("1")-3
    if b < 13 or any(row[i] for i in range(b, b+3)):
        raise ValueError("missing 0001 clock")
    data = []
    for i in range(12, b, 2):
        if row[i]:
            return body("".join(data))+1, b, b-i-1
        data.append(str(row[i+1]))
    raise ValueError("missing tape delimiter")


@dataclass(frozen=True)
class Offer:
    age: int
    tick: int
    site: int
    head: str
    slot: int


def stream(program, row, count, backend="auto"):
    """Read the unedited edge at exact dates, using its proved period."""
    if count < 0:
        raise ValueError("negative command count")
    age, b, extra = boot(row)
    _, phase = sample(row, [(t, b+t, 1) for t in range(4)], backend)
    for _ in range(count):
        unit = age & -age
        rank = unit.bit_length()-1
        v = age // unit
        if v == 1:
            return
        tick = 4*UNIT*age-3*v
        head = phase[tick % 4]
        slot = 14*age+5-7*(v >> 32)+14*extra
        yield Offer(age, tick, b+tick, head, slot)
        added = program.rules[(rank//3) % len(program.rules)] if head == "1" else ""
        age += (1 if head == "1" else 3)*unit + (body(added) << age.bit_length())


def _observe(row, base, backend, carry=0, *, slot):
    """Sample both 4,096-bit windows and carry eastern sites [0,carry)."""
    points = [(base+69108, 168, 1), (base+69116, 165, 1), (base+69556, -8, 1)]
    points.extend((base+offset+i, -881, 1) for offset in (70515, 183726)
                  for i in range(len(VERTICAL)))
    if carry:
        points.append((base+UNIT, 0, carry))
    name, (a, b, pin, *raw) = sample(row, points, backend)
    east = raw.pop() if carry else ""
    column = "".join(raw)
    hit = a == "1" and b == "0" and slot % 14 == 5
    if (pin == "1") != hit or (column == VERTICAL*2) != hit:
        raise AssertionError((a, b, pin, hit))
    if not column.endswith(VERTICAL):
        raise AssertionError("missing confirmation word")
    return (name, a+b, hit), east


def startup(tape, extra="", backend="auto", *, west=None):
    """Full raw check of slot five. Optional west is the six-slot prefix."""
    from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import lyric, western

    if west is None:
        west = western(tuple(map(lyric, range(6))), backend)
    if len(west) != 6*UNIT:
        raise ValueError("need six slots of western stock")
    return _observe(install(tape, extra, west), 5*UNIT, backend, slot=5)[0]


def prefix_east(last):
    """Eastern interval [0,edge) of the common cone through slot last."""
    if not 0 <= last <= 19:
        raise ValueError("supported range is 0 through 19")
    edge = last*UNIT+183726+len(VERTICAL)-881
    n = (edge-12+15)//16
    if n > 672987:
        raise AssertionError("prefix too short")
    return (bits(PACKETS[1], 8)+"0000"+"0100000000000000"*n)[:edge]


def fixed_prefix(last=19, backend="auto"):
    """Exact split cones. All Fixed inputs share 672,987 initial zero letters.

    At a return the west is known, and only one slot of it is in the
    next cone. Carry every eastern bit that can affect the final sample.
    """
    from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import lyric, western

    east = prefix_east(last)
    for k in range(last+1):
        stock = western((lyric(k),), backend)
        carry = len(east)-UNIT if k < last else 0
        result, east = _observe(Row(stock+east, -UNIT), 0, backend, carry, slot=k)
        yield k, *result


def memory_command(policy, k, marker=4):
    """Western command before any fresh pickup has been read."""
    from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import latch as release

    if policy == "confirm":
        return (3, 14) if k % 14 == 5 else (4, 10)
    if policy == "guard":
        if marker < 0:
            raise ValueError("marker slot must be nonnegative")
        if k <= marker+1:
            return 4, 15 if k == marker else 0
    if policy in ("release", "east", "paired", "heartbeat", "guard"):
        return release(k)
    raise ValueError("unknown memory policy")


def memory_step(policy, k, saved, fresh, marker=4):
    """Return wire selector, two-bit label, pin, and next stored bit."""
    command = memory_command(policy, k, marker)
    grant = k % 14 == 5 and fresh == ("10" if policy in ("paired", "heartbeat") else "1")
    after = saved or grant
    pulse = not after if policy == "heartbeat" else after
    if policy in ("paired", "heartbeat") and k % 14 == 5:
        return (5, 8), "11" if after else "01", pulse, after
    first = "0" if policy in ("east", "paired", "heartbeat") and saved else fresh[0]
    label = first+str(int(saved))
    if policy == "guard" and k <= marker+1:
        return command, label, False, k == marker
    return command, label, saved and grant if policy == "confirm" else pulse, after


def memory_prefix(last=5, backend="auto", *, policy="release", marker=4, checkpoint=None):
    """Run the CM2 prefix with a physical register program.

    For the scaled guard demonstration the slot that writes the marker
    is supplied as a small integer. Guard.stop in Lean is much larger.
    """
    from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import east_western, route, western

    supply = western
    contacts = [(69193, 220, 1)]
    if policy in ("east", "paired", "heartbeat"):
        supply = east_western
        contacts = [(69108, 168, 1)]
    if policy in ("paired", "heartbeat"):
        from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import paired_western
        supply = paired_western
        contacts.append((69116, 165, 1))
    if policy == "heartbeat":
        from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import heartbeat_western
        supply = heartbeat_western
    east = bits(PACKETS[0], 8)+prefix_east(last)[8:]
    saved = False
    for k in range(last+1):
        if checkpoint is not None:
            checkpoint(k, east)
        stock = supply((memory_command(policy, k, marker),), backend)
        carry = len(east)-UNIT if k < last else 0
        points = contacts+[(69537, 4, 2), (69556, -8, 1)]
        points.extend((offset+i, -881, 1) for offset in (70515, 183726)
                      for i in range(len(VERTICAL)))
        if carry:
            points.append((UNIT, 0, carry))
        name, samples = sample(Row(stock+east, -UNIT), points, backend)
        fresh = "".join(samples[:len(contacts)])
        label, pin, *raw = samples[len(contacts):]
        east = raw.pop() if carry else ""
        command, expected, hit, after = memory_step(policy, k, saved, fresh, marker)
        if label != expected or (pin == "1") != hit:
            raise AssertionError((k, label, expected, fresh, saved, pin, hit))
        launch, confirm, final = route(*command, int(label, 2), inverted=policy == "heartbeat")
        column = "".join(raw)
        if (column.startswith(VERTICAL) != (launch == 0) or
                (column[486] == "1") == hit or
                column.endswith(VERTICAL) != (confirm == 0) or (column == VERTICAL*2) != hit or
                final != (2 if after else 4)):
            raise AssertionError(("alarm", k, saved, fresh, pin, hit, launch, confirm, final))
        saved = after
        if carry and east[:8] != bits(PACKETS[int(saved)], 8):
            raise AssertionError(("register", k, saved, east[:8]))
        yield k, name, fresh, hit


# Indexed by early + 2*(1-late). All use the editable latch table 010.
WITNESSES = ("11110", "00101", "00100", "11111")


def cycle(word):
    """Check the exact phase and tape recurrence used in TrackLyricCycle."""
    program = latch("010")
    queue = deque(encode(word))
    first = None
    minimum = len(queue)
    for k in range(392):
        if k == 208:
            first = k % 8, tuple(queue)
        minimum = min(minimum, len(queue))
        if queue.popleft() == "1":
            queue.extend(program.rules[k % 8])
    if first != (392 % 8, tuple(queue)) or minimum < 23:
        raise AssertionError(("source cycle", word, minimum))
    return minimum


def witnesses(backend="auto", *, west=None):
    """One shared western prefix. Four literal, unedited light cones."""
    for state, word in enumerate(WITNESSES):
        minimum = cycle(word)
        name, pair, hit = startup(encode(word), backend=backend, west=west)
        if int(pair[0])+2*(1-int(pair[1])) != state or hit != (state == 3):
            raise AssertionError(("witness", word, pair, hit))
        yield word, minimum, name, pair, hit


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--payload", default="010")
    parser.add_argument("--word", default="00100")
    parser.add_argument("--extra", default="")
    parser.add_argument("--count", type=int, default=500)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--startup", action="store_true")
    parser.add_argument("--witnesses", action="store_true",
                        help="full six-slot replay of the four nonshort cycles for payload 010")
    parser.add_argument("--fixed-prefix", type=int, metavar="LAST",
                        help="replay the common CM2 prefix through slot LAST, up to 19")
    parser.add_argument("--direct-prefix", action="store_true",
                        help="replay common slot 5 as a single unsplit cone")
    parser.add_argument("--memory", choices=("release", "confirm", "east", "paired", "heartbeat", "guard"),
                        help="select the one-bit western receiver for --fixed-prefix")
    parser.add_argument("--marker", default=4, type=int, help="small guard write slot for replay")
    args = parser.parse_args()
    if args.memory and args.fixed_prefix is None:
        parser.error("--memory needs --fixed-prefix LAST")
    if args.direct_prefix:
        print(5, *startup(encode("0"*170000), backend=args.backend))
        raise SystemExit
    if args.fixed_prefix is not None:
        replay = (memory_prefix(args.fixed_prefix, args.backend, policy=args.memory, marker=args.marker)
                  if args.memory else fixed_prefix(args.fixed_prefix, args.backend))
        for entry in replay:
            print(*entry, flush=True)
        raise SystemExit
    if args.witnesses:
        for entry in witnesses(args.backend):
            print(*entry, flush=True)
        raise SystemExit
    tape = encode(args.word)
    data = install(tape, args.extra)
    events = list(stream(latch(args.payload), data, args.count, args.backend))
    print("external requests", len(events))
    print("first matching commands", [k for k, e in enumerate(events) if e.slot % 14 == 5][:12])
    if args.startup:
        name, pair, hit = startup(tape, args.extra, args.backend)
        print(name, "slot 5 raw pair", pair, "spurious alarm" if hit else "no alarm")
