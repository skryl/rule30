"""Canal generation clocks and finite physical readouts.

The parity table uses a 20-cell header. Its examples are algebraic.
Use --physical for an ordinary orbit with a smaller header.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body, evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL, tick, verify_safe

PARITY = Program(("", "0", "00", "1"))
SHELL = 0xBCE4FC8
HIGH = SHELL | 1 << 30


def feed(p, word, start=0):
    for i, a in enumerate(binary(word)):
        yield p.rules[(start+i) % len(p.rules)] if a == "1" else ""


def span(p, word, start, depth):
    """Sum ordinary strobe counts directly over the input blocks."""
    t = 0
    for i, v in enumerate(feed(p, word, start)):
        t += (1 if word[i] == "1" else 3) << (3*(start+i))
        t += body(v) << (3*depth)
        depth += len(v)
    return t, depth


@dataclass(frozen=True)
class Slot:
    z: str
    count: int
    strobe: int
    extra: int

    @property
    def period(self):
        return 1 << max(1, len(self.z))

    @property
    def time(self):
        return self.period*self.strobe

    @property
    def stations(self):
        return self.time+5+self.extra

    @property
    def base(self):
        return 41*self.stations

    @property
    def arrival(self):
        return self.time+55+129*self.stations


def select(p, word, extra=0, rounds=2):
    if extra < 0 or rounds not in (1, 2):
        raise ValueError("need a nonnegative separation and one or two rounds")
    k = len(binary(word))
    t, depth = span(p, word, 0, k)
    if rounds == 2:
        d = depth
        for rule in feed(p, word):
            local, d = span(p, rule, k, d)
            k += len(rule)
            t += local
        if k != depth:
            raise AssertionError("inconsistent second address")
    return Slot(header(p), k, t, extra)


def tape(word):
    return "".join("01"+a+"00110" for a in binary(word))+"0101"


def parity(word, extra=0):
    """Independent source check after the installer has selected its slot."""
    w = tape(word)
    s = select(PARITY, w, extra)
    states = list(PARITY.states(w, s.count+1))
    marks = [i for i, (phase, v) in enumerate(states)
             if not phase and v.startswith("1")]
    h = word.count("1")
    writes = sum(v[0] == "1" and bool(PARITY.rules[phase])
                 for phase, v in states[:s.count-1])
    if (len(w) != 8*len(word)+4 or s.count != 12*len(word)+2*h+6 or
            states[len(w)] != (0, "0"*(4*len(word)+2*h+1)+"1") or
            states[s.count-1] != (1+2*(h % 2), "1") or
            states[s.count] != (0 if h % 2 else 2, str(h % 2)) or
            s.strobe != launch(3*s.count, states[s.count][1])-launch(0, w) or
            writes != 3*len(word)+h+2 or marks != ([s.count] if h % 2 else [])):
        raise AssertionError("source or timing")
    return s, writes, s.arrival if marks else None


def latch(high):
    """Close the prefix with every possible new high bit at each tick."""
    width, states, limit = 36, {HIGH if high else SHELL}, 55 if high else 44
    for j in range(limit+1):
        yield width, tuple(sorted(states))
        if j == limit:
            if high:
                if width < 16 or any(x % 65536 != PACKET for x in states):
                    raise AssertionError("missing packet")
            elif width < 11 or any(x % 2048 not in SAFE for x in states):
                raise AssertionError("missing lock")
            return
        c = COLUMNS[0] >> ((8+j) % 13) & 1
        if not c and any(x & 1 for x in states):
            raise AssertionError("early report")
        states = {tick(x | b << width, c) % (1 << width)
                  for x in states for b in (0, 1)}
        diff, ref = 0, min(states)
        for x in states:
            diff |= x ^ ref
        if diff:
            width = min(width, (diff & -diff).bit_length()+5)
            states = {x % (1 << width) for x in states}


def inverse_byte(pair, value, size=8):
    """Solve Rule 30 to the west over one contiguous output chunk."""
    out = 0
    for i in reversed(range(size)):
        new = ((value >> i) & 1) ^ int(bool(pair))
        pair = (pair & 1)*2 + new
        out |= new << i
    return out, pair


BACK = tuple(tuple(inverse_byte(pair, x) for x in range(256)) for pair in range(4))


def fit_trace(boundaries, end, width):
    """The final value at the inspection tap is deliberately unavailable."""
    nbytes, bits = divmod(width, 8)
    data = bytearray(end.to_bytes(nbytes+bool(bits), "little"))
    for pair in reversed(boundaries):
        if bits:
            data[-1], pair = inverse_byte(pair, data[-1], bits)
        for k in reversed(range(nbytes)):
            data[k], pair = BACK[pair][data[k]]
    return int.from_bytes(data, "little")


def ray(s, word):
    """Return the finite right ray from the highest changing tap."""
    seed = evolve((1 << (len(s.z)+1)) | int(s.z[::-1], 2) << 1 | 1, 1) | 1
    j = 3*s.count
    power = s.period << (j+1)
    ref = seed << (2*power)
    position = 2*power+1-(ref ^ evolve(ref, power)).bit_length()
    return evolve(seed << position, s.period*(launch(0, word)+(3 << j)))


@lru_cache(maxsize=4)
def install(s, word):
    if s.count < 2:
        raise ValueError("inspection needs at least two commands")
    z = ray(s, word)
    upper = z
    boundaries = []
    for _ in range(s.time):
        boundaries.append(upper & 3)
        upper = evolve(upper, 1)
    start = 41*s.extra+1
    width = s.base+31-s.time-start
    wall = "".join(str(COLUMNS[k % 533] >> 8 & 1) for k in range(width-30))
    target = int(wall, 2) | SHELL << (width-30)
    patch = fit_trace(boundaries, target, width)
    return Row(f"{patch | z << width:b}"[::-1], start, WALL)


def physical(p, word, extra=0, rounds=1, backend="auto", edit=False, full=False):
    """Read the exact orbit through the launch. Optionally track every tick
    at the far detector through the predicted arrival and a further 13 ticks.
    """
    s = select(p, word, extra, rounds)
    x = install(s, word)
    b, t = s.base, s.time
    pin = b+31-t
    high = list(p.states(word, s.count))[-1][1].startswith("1") ^ edit
    windows = {(u, pin+u, 2) for u in range(t+1)}
    windows.update((u, 0, 2) for u in range((s.arrival if full else t)+14))
    windows.update((t+u, b, 2) for u in range(56))
    windows.update(((t, b+1, 36), (t+55, b+1, 16), (t+44, b+1, 11)))
    windows = sorted(windows)
    used, rows = sample(x, windows, backend, flip=(t, b+31) if edit else None)
    raw = dict(zip(windows, rows, strict=True))
    y = ray(s, word)
    for u in range(t+1):
        if int(raw[u, pin+u, 2][::-1], 2) != y & 3:
            raise AssertionError("changed ray")
        y = evolve(y, 1)
    key = int(raw[t, b+1, 36][::-1], 2)
    if key != (HIGH if high ^ edit else SHELL):
        raise AssertionError("switch not fitted")
    local = next((u for u in range(56) if raw[t+u, b, 2] == "01"), None)
    if local != (55 if high else None):
        raise AssertionError("local result")
    if high and int(raw[t+55, b+1, 16][::-1], 2) != PACKET:
        raise AssertionError("missing packet")
    if not high and int(raw[t+44, b+1, 11][::-1], 2) not in SAFE:
        raise AssertionError("missing lock")
    first = next((u for u in range((s.arrival if full else t)+14)
                  if raw[u, 0, 2] == "01"), None)
    if first != (s.arrival if high and full else None):
        raise AssertionError("detector result")
    return used, t, local, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--physical", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    slot, count, alarm = parity(args.word, args.extra)
    print("tape", tape(args.word), "commands", slot.count, "prior writes", count)
    print("last write tick", slot.time, "first hit", alarm)
    verify_safe()
    for high in (True, False):
        list(latch(high))
    if args.physical:
        for flipped in (False, True):
            print("small example, flip", flipped,
                  physical(Program(("1",)), "01", args.extra, backend=args.backend,
                           edit=flipped, full=True))
