"""A NAND write selects one of two distant cells on the PORT_WRITE orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import cone, sample
from research.general.port_write.port_write import GATE, bits, coast, decode, initial, integer, repeat
from research.general.rule30.rule30 import Row, binary
from research.watch_head.mux.watch_head_mux import PAD, Event, _INVERSE, background, code, seed as command_field


def delay(k):
    if not isinstance(k, int) or k < 1:
        raise ValueError("choose a positive delay multiplier")
    return 8192*k


def encode(inputs, k=1, payload=""):
    """Translate the whole original gate left by n. The receiver is at 21."""
    if len(binary(inputs)) != 4:
        raise ValueError("supply four bits A, B, C, D")
    a, b, c, d = inputs
    n = delay(k)
    packet = bits(915 + 4*int(c) + 8*int(d), 46)
    data = initial(a+"0"+b) + "1" + "0"*(2*n+2) + packet + binary(payload)
    row = repeat((), GATE, data)
    return replace(row, start=row.start-n)


def receive(column):
    """First one starts a 45-tick countdown. Only one stationary cell is read."""
    trigger = None
    for tick, bit in enumerate(column):
        if trigger is None:
            if bit == 1:
                trigger = tick
        elif tick == trigger+45:
            return trigger, bit
    raise ValueError("the receiver has not latched an answer yet")


@dataclass(frozen=True)
class Reading:
    backend: str
    write: int
    echo: int
    trigger: int
    answer: int


def replay(inputs, k=1, payload="", backend="auto", *, flip=False):
    """Check the write and its return independently of the receiver."""
    row = encode(inputs, k, payload)
    n = delay(k)
    a, b, c, d = map(int, inputs)
    if flip and (a or b):
        raise ValueError("the single-write comparison uses A=B=0")
    windows = [(t, 21, 1) for t in range(n+38)]
    windows += [(14, -1-n, 1), (n+14, -1, 1)]
    windows.sort()
    used, raw = sample(row, windows, backend, flip=(14, -1-n) if flip else None)
    trace = {(t, j): int(bit) for (t, j, _), bit in zip(windows, raw)}
    trigger, answer = receive(trace[t, 21] for t in range(n+38))
    write = trace[14, -1-n]
    echo = trace[n+14, -1]
    if write != 1-a*b or echo != (write ^ flip):
        raise AssertionError(("NAND write", write, echo))
    if trigger != n-8 or answer != (c if echo else d):
        raise AssertionError(("receiver", trigger, answer))
    return Reading(used, write, echo, trigger, answer)


def incoming(x, ticks, width=46):
    """Low bits of the packet advancing left through the gap."""
    for _ in range(ticks):
        x = ((x << 2) ^ (x | (x << 1))) & ((1 << width)-1)
    return x


def certify():
    """Recompute the finite period and collision tables from the Lean proof."""
    for a, b in product(range(2), repeat=2):
        z = 0x154bb + ((0x23e + a + 256*b) << 17)
        y = coast(z, 14)
        if coast(z, 8192) != z or (y >> 1 & 1) != 1-a*b:
            raise AssertionError(("near word", a, b))
        if a == b == 0 and coast(y ^ 2, 8192) != y ^ 2:
            raise AssertionError("edited near word")
        for c, d in product(range(2), repeat=2):
            u = 915 + 4*c + 8*d
            front = incoming(u, 128)
            if incoming(front, 8) != front:
                raise AssertionError(("packet", c, d))
            second = coast(z | (front << 29), 14)
            if second >> 1 & 1 != 1-a*b or coast(second, 23) & 1 != (d if a*b else c):
                raise AssertionError(("meeting", a, b, c, d))
            if a == b == 0 and coast(second ^ 2, 23) & 1 != d:
                raise AssertionError(("edited meeting", c, d))


LEAD = 0xAA5D9A4CEB7522D18701BE34F047


@lru_cache(maxsize=32)
def _controller(cards):
    """The inverse of H^98 fills just the 24m+1 low controller bits."""
    row = command_field(0, cards)
    width = 24*len(cards)+1
    target = integer("".join(str(row[i]) for i in range(1-width, 1)))
    controller = decode(target | (coast(LEAD, 98) << width), width+112, 98)
    if controller >> width != LEAD:
        raise AssertionError("wrong launch program")
    return controller, target


@dataclass(frozen=True)
class RelayLayout:
    """Two finite words on an otherwise blank row, separated by 2N zeros."""
    span: int
    near: int
    packet: int

    @property
    def exponent(self):
        return 69+13*((self.span-125)//24)

    @property
    def delay(self):
        return 1 << self.exponent

    @property
    def start(self):
        return 12-self.delay-self.span

    def __getitem__(self, site):
        j = site-self.start
        if 0 <= j < self.span:
            return self.near >> j & 1
        k = site-self.delay-12
        return self.packet >> k & 1 if 0 <= k < 73 else 0


def relay_layout(inputs, cards):
    """Encode four literal inputs and a prepared list of record pairs."""
    if len(binary(inputs)) != 4:
        raise ValueError("supply four bits A, B, C, D")
    a, b, c, d = map(int, inputs)
    cards = tuple(cards)
    ctl, _ = _controller(cards)
    span = 125+24*len(cards)
    near = ctl | ((0xC3E + a + 256*b) << (span-12))
    return RelayLayout(span, near, 0x108 + 2*c + 4*d)


@dataclass(frozen=True)
class RelayTrace:
    layout: RelayLayout
    write: int
    echo: int
    answer: int
    events: tuple


def relay(inputs, cards, *, flip=False, flip_answer=False, flip_record=None):
    """Replay the collision and writes using the proved N-tick return.

    The first N steps are skipped analytically. The returned answer is
    sampled at N+98 before any flip_answer. A record edit (i, "A"/"B")
    occurs after the write and before the new address is transmitted.
    """
    cards = tuple(cards)
    row = relay_layout(inputs, cards)
    a, b, c, d = map(int, inputs)
    if flip and (a or b):
        raise ValueError("the single-write comparison uses A=B=0")
    if int(flip) + int(flip_answer) + int(flip_record is not None) > 1:
        raise ValueError("choose at most one diagnostic edit")
    if flip_record is not None:
        i, field = flip_record
        if i not in range(len(cards)) or field not in ("A", "B"):
            raise ValueError("choose a record index and A or B")
    width = row.span-124
    write = coast(row.near, 14) >> (width+96) & 1
    front = incoming(row.packet, 128, 73)
    if incoming(front, 8, 73) != front:
        raise AssertionError("remote packet period")
    # Relay.returns and Relay.delivered identify this entire window.
    meet = row.near | (front << row.span)
    post = coast(meet, 14)
    if flip:
        # Relay.intervention proves the early edit arrives here in isolation.
        post ^= 1 << (width+96)
    echo = post >> (width+96) & 1
    if write != 1-a*b or echo != (write ^ flip):
        raise AssertionError(("NAND", write, echo))
    # Only the protected tape, zero and result are fixed by this cone.
    # Continue with zeros to their right. All checks below are independent
    # of this choice by Relay.Start.run and Relay.Start.resume.
    state = coast(post, 84) & ((1 << (width+1))-1)
    answer = state >> width
    if answer != 1-(d if echo else c) or state & ((1 << width)-1) != _controller(cards)[1]:
        raise AssertionError(("launch", answer, state))
    if flip_answer:
        state ^= 1 << width
    p = answer ^ flip_answer
    events = []
    for i, pair in enumerate(cards):
        origin = 24*(len(cards)-i-1)
        if state >> origin & 0x3FFFFFF != code(pair) | (p << 25):
            raise AssertionError(("command", i))
        x, y = map(int, pair)
        read = coast(state, 9)
        if (read >> (origin+7) & 1, read >> (origin+5) & 1) != (x, y):
            raise AssertionError(("reread", i))
        written = coast(read, 3)
        u, v = x ^ (1-p), y ^ p
        if written >> origin & 255 != 17 + 32*v + 64*p + 128*u:
            raise AssertionError(("write", i))
        if flip_record == (i, "A"):
            written ^= 1 << (origin+7)
        if flip_record == (i, "B"):
            written ^= 1 << (origin+5)
        state = coast(written, 4)
        expected = (u ^ (flip_record == (i, "A")), v ^ (flip_record == (i, "B")))[p]
        if state >> origin & 3 != 2*expected:
            raise AssertionError(("send", i))
        sent = state >> (origin+1) & 1
        events.append(Event(i, row.delay+110+16*i, -22-8*i, p, pair, f"{u}{v}", sent))
        p = sent
    return RelayTrace(row, write, echo, answer, tuple(events))


@lru_cache(maxsize=16)
def _flight_controller(k, cards):
    """Invert the known tape through the 2N zero strip, in whole bytes."""
    n = 16*k
    target = command_field(0, cards)
    if (target[-2], target[-1]) != (1, 1):
        raise AssertionError("the packet must supply the last two command bits")
    _, ring = background()
    # Flight.tail gives this bound. Try a shorter cut and verify one
    # complete period beyond the part touched by the finite patch.
    base = 1000+1784*len(cards)
    bound = base+1760*k
    width = base+2*n
    while True:
        start = -n-width
        word = integer(cone(target, -width-2, -2))
        data = bytearray(word.to_bytes(width//8, "big"))
        for _ in range(n):
            high = 0
            for i, byte in enumerate(data):
                old = _INVERSE[high][byte]
                data[i] = old
                high = old & 3
        # The next outward cell has ground index start-1-2-8k.
        phase = (2+8*k-start-938) % 1784
        left = ring[phase:] + ring[:phase]
        row = Row(bits(int.from_bytes(data, "big"), width) + "0"*(2*n), start, left)
        low = start-n-1784
        raw = integer(cone(row, low-n, n))
        if coast(raw, n) & ((1 << -low)-1) == integer(cone(target, low-2, -2)):
            return row
        if width == bound:
            raise AssertionError("periodic tape failed to load")
        width = min(2*width, bound)


def flight_layout(inputs, pairs=(), k=1):
    """AB are literal packet bits. CD is the first compiled command."""
    if len(binary(inputs)) != 4:
        raise ValueError("supply four bits A, B, C, D")
    if not isinstance(k, int) or k < 1:
        raise ValueError("choose a positive delay multiplier")
    row = _flight_controller(k, (inputs[2:],) + tuple(pairs))
    return replace(row, data=row.data+"1"+inputs[:2])


@dataclass(frozen=True)
class FlightTrace:
    backend: str
    arrival: int
    write: int
    events: tuple


def flight(inputs, pairs=(), k=1, extra=4, backend="auto", *, flip=False):
    """Simulate the NAND packet, collision and a prefix of the infinite writes."""
    pairs = tuple(pairs)
    row = flight_layout(inputs, pairs, k)
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("choose a nonnegative number of default commands")
    n = 16*k
    a, b = map(int, inputs[:2])
    w = 1-a*b
    checks = []
    for t in range(3, n+1):
        bit = w ^ ((t-3) & 1) ^ (flip and t > 3)
        checks.append((t, n-t, "110"+str(bit)))
    cards = (inputs[2:],) + pairs
    p = a*b ^ flip
    events = []
    for i, pair in enumerate(cards + ("01",)*extra):
        tick, site = n+16*i, 2-8*i
        block = code(pair) if i < len(cards) else PAD
        x, y = map(int, pair)
        u, v = x ^ (1-p), y ^ p
        sent = (u, v)[p]
        checks.extend([
            (tick, site-24, bits(block, 24)+f"0{p}"),
            (tick+9, site-8, str(x)),
            (tick+9, site-10, str(y)),
            (tick+12, site-12, f"10001{v}{p}{u}"),
            (tick+16, site-8, f"0{sent}"),
        ])
        events.append(Event(i, tick+12, site-7, p, pair, f"{u}{v}", sent))
        p = sent
    windows = [(t, j, len(expected)) for t, j, expected in checks]
    used, raw = sample(row, windows, backend, flip=(3, n) if flip else None)
    for (tick, site, expected), actual in zip(checks, raw):
        if actual != expected:
            raise AssertionError((tick, site, expected, actual))
    return FlightTrace(used, n, int(raw[0][-1]), tuple(events))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="?", default="0010", help="bits ABCD, with CD a command in flight mode")
    parser.add_argument("--multiple", type=int, default=1, help="delay in units of 8192, or 16 with --flight")
    parser.add_argument("--payload", default="", help="extra data beyond the packet")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flip", action="store_true", help="invert the NAND after tick 14, or 3 with --flight")
    parser.add_argument("--certify", action="store_true", help="also check the finite tables")
    parser.add_argument("--flight", action="store_true", help="fly a NAND into an infinite tape")
    parser.add_argument("--extra", type=int, help="default commands after --flight records")
    parser.add_argument("--pairs", nargs="+", help="replay a chain of AB record pairs")
    parser.add_argument("--flip-answer", action="store_true", help="invert the first destination")
    parser.add_argument("--flip-record", nargs=2, metavar=("INDEX", "FIELD"),
                        help="invert A or B after one write in the chain")
    args = parser.parse_args()
    if args.flight and (args.payload or args.flip_answer or args.flip_record):
        parser.error("--flight uses the fixed packet and supports --flip only")
    if not args.flight and args.extra is not None:
        parser.error("--extra requires --flight")
    if args.pairs and not args.flight and (args.multiple != 1 or args.payload or args.backend != "auto"):
        parser.error("--pairs uses a fixed delay, a finite seed and a compressed replay")
    if not args.pairs and (args.flip_answer or args.flip_record):
        parser.error("--flip-answer and --flip-record require --pairs")
    if args.certify:
        certify()
        print("Verified the two period checks, 16 meetings and four interventions")
    if args.flight:
        trace = flight(args.inputs, args.pairs or (), args.multiple,
                       4 if args.extra is None else args.extra, args.backend, flip=args.flip)
        print(trace.backend, "packet AB", args.inputs[:2], "first pair CD", args.inputs[2:])
        print("NAND at tick 3, site", trace.arrival, "=", trace.write)
        if args.flip:
            print("Diagnostic flip immediately after the NAND")
        print("Launch at tick", trace.arrival, "site 3 =", trace.events[0].address)
        for event in trace.events:
            print(event.tick, "address", event.address, "old", event.old,
                  "written", event.written, "sent", event.sent)
        return
    if args.pairs:
        edit = (int(args.flip_record[0]), args.flip_record[1]) if args.flip_record else None
        trace = relay(args.inputs, args.pairs, flip=args.flip,
                      flip_answer=args.flip_answer, flip_record=edit)
        print("Compressed replay, N = 2^" + str(trace.layout.exponent), "ABCD", args.inputs)
        print("NAND at 14 =", trace.write, "at N+14 =", trace.echo)
        print("Answer at site -14, tick N+98 =", trace.answer)
        for event in trace.events:
            print("N+" + str(event.tick-trace.layout.delay), "address", event.address,
                  "old", event.old, "written", event.written, "sent", event.sent)
        return
    result = replay(args.inputs, args.multiple, args.payload, args.backend, flip=args.flip)
    n = delay(args.multiple)
    print(result.backend, "ABCD", args.inputs, "C and D at", n+15, n+16)
    print("NAND at tick 14, site", -1-n, "=", result.write)
    if args.flip:
        print("Diagnostic flip immediately after the write")
    print("Return at tick", n+14, "site -1 =", result.echo)
    print("First 1 at site 21 on tick", result.trigger)
    print("Answer at site 21 on tick", result.trigger+45, "=", result.answer)


if __name__ == "__main__":
    main()
