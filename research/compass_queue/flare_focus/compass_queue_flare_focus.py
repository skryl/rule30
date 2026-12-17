"""A real moving Queue tap at a selected first-pass command.

The prefix and remaining length set the schedule. The ordinary orbit
determines a stationary detector's answer. Concrete materialization
is expensive even at short lengths. Use schedule() alone for long
inputs. A diagnostic flip is confined to a separate trajectory.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body, launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_nor.compass_queue_flare_nor import PROGRAM, destination, tape
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary

APPEND = Program(("1", "", ""))
KEYS = (721, 9937)


@dataclass(frozen=True)
class Origin:
    row: Row
    edge: int
    right: int
    period: int


def raw_origin(program):
    """An origin for any table, including an all-empty one."""
    raw = "".join(program.rules)
    initial = int(("1"+raw+"1")[::-1], 2)
    x = evolve(initial << 2, 1)
    return Origin(Row(f"{x:0{len(raw)+4}b}"[::-1], -2), 0, len(raw)+2,
                  1 << max(1, len(raw)))


NEAR = Origin(Row(destination(0, ""), 9, LEFT), 36, 42, 2)


@dataclass(frozen=True)
class Schedule:
    address: int
    writes: str
    strobes: int
    opening: int
    pin: int
    positive_alarm: int


def schedule(program, prefix, remaining, origin=None):
    binary(prefix)
    if remaining < 0:
        raise ValueError("negative suffix length")
    q = origin or raw_origin(program)
    j = 3*len(prefix)
    batch = "".join(program.rules[i % len(program.rules)]
                    for i, b in enumerate(prefix) if b == "1")
    n = (1 << j)-launch(0, prefix)+(body(batch) << (j+3*remaining))
    t = q.period*n
    return Schedule(j, batch, n, t, 159+104*t, 315+209*t)


@lru_cache(maxsize=128)
def tap(q, k):
    """The rightmost disagreement after 2**k strobes."""
    width = 16
    while True:
        a = q.edge-width
        y = int(cone(q.row, a, q.right)[::-1], 2)
        diff = y ^ evolve(y, q.period << k)
        if diff:
            return a+diff.bit_length()-1
        width *= 2


def upper(q, k, age):
    a = tap(q, k)
    x = int(cone(q.row, a, q.right)[::-1], 2)
    return evolve(x, q.period*(age % (2 << k)))


def _chunk(y, state, w):
    for i in reversed(range(w)):
        low = (y >> i & 1) ^ int(bool(state & 3))
        state = (state << 1) | low
    return state & ((1 << w)-1)


_REVERSE = tuple(_chunk(x, s, 8) for s in range(4) for x in range(256))


def _inverse(y, w, above):
    """Right-to-left recurrence in bytes with two boundary bits."""
    count, tail = divmod(w, 8)
    upper_part = _chunk(y >> (8*count), above, tail)
    state = ((above << tail) | upper_part) & 3
    a = bytearray(y.to_bytes(count+1, "little"))
    a[count] = upper_part
    for i in reversed(range(count)):
        a[i] = _REVERSE[(state << 8) | a[i]]
        state = a[i] & 3
    return int.from_bytes(a, "little")


@dataclass(frozen=True)
class Layout:
    plan: Schedule
    age: int
    ray: int
    polarity: int
    top: int
    width: int


def layout(program, prefix, suffix, origin=None):
    q = origin or raw_origin(program)
    s = schedule(program, prefix, len(binary(suffix)), q)
    k = s.address+1
    ray = tap(q, k)
    age = launch(0, prefix+suffix)
    polarity = 1 ^ (upper(q, k, 1 << s.address) & 1)
    top = upper(q, k, age)
    width = s.pin-s.opening-9+q.right-ray
    return Layout(s, age, ray, polarity, top, width)


def _lower(plan, polarity):
    a = plan.pin-17
    wall = "".join(bit(37+i-a) for i in range(9, a))
    return wall+f"{KEYS[polarity]:017b}"[::-1]


def _encode(g):
    s = g.plan
    width = s.pin-9
    y = int(_lower(s, g.polarity)[::-1], 2)
    highs = []
    z = g.top
    for _ in range(s.opening):
        highs.append(z & 3)
        z = evolve(z, 1)
    for above in reversed(highs):
        width -= 1
        y = _inverse(y >> 1, width, above)
    return Row(f"{(y | (g.top << width)):0{g.width}b}"[::-1], 9, LEFT)


def encode(program, prefix, suffix, origin=None):
    """Focus.test at a given split, before the optional phase check."""
    return _encode(layout(program, prefix, suffix, origin))


def selected(program, word, count, mark):
    """Focus.Any.code with a constant requested prefix length."""
    binary(word)
    if count < 0 or not 0 <= mark < len(program.rules):
        raise ValueError("invalid count or phase")
    if count > len(word) or count % len(program.rules) != mark:
        return encode(program, "", "")
    return encode(program, word[:count], word[count:])


@dataclass(frozen=True)
class Record:
    backend: str
    opening: int
    pin: int
    polarity: int
    previous_moves: int
    promoted_tape: str
    diagnostic: bool
    first_alarm: int | None


def replay(program, prefix, suffix, *, origin=None, backend="auto", diagnostic=False):
    q = origin or raw_origin(program)
    g = layout(program, prefix, suffix, q)
    s = g.plan
    t = s.opening
    row = _encode(g)
    states = list(program.states(prefix+suffix, len(prefix)))
    if states[-1][1] != suffix+s.writes:
        raise AssertionError("wrong first generation")
    height = q.right-g.ray
    if evolve(g.top, q.period << (s.address+1)) ^ g.top != 1:
        raise AssertionError("wrong physical tap")
    header = "".join(program.rules)
    fetched = evolve(g.top, q.period-1) >> (q.edge+1-g.ray)
    if fetched % (1 << len(header)) != int(header[::-1] or "0", 2):
        raise AssertionError("wrong raw header")
    commands = []
    for i, (p, v) in enumerate(states):
        z = launch(3*i, v)-g.age
        if p != i % len(program.rules) or z != schedule(
                program, prefix[:i], len(prefix+suffix)-i, q).strobes:
            raise AssertionError("source launch mismatch")
        if i and z <= commands[-1][0]//q.period:
            raise AssertionError("non-increasing command times")
        commands.append((q.period*z, s.pin-t+q.period*z, height))
    if commands[-1][0] != t:
        raise AssertionError("wrong opening time")
    hit = s.positive_alarm
    windows = [(u, -2, 4) for u in range(hit+12)]
    windows.extend(commands)
    windows.extend(((t, 9, s.pin-9), (t+3, s.pin-10, 8)))
    windows.sort()
    mode, data = sample(row, windows, backend, flip=(t, s.pin) if diagnostic else None)
    values = dict(zip(windows, data, strict=True))
    if values[t, 9, s.pin-9] != _lower(s, g.polarity):
        raise AssertionError("key missing")
    for i, command in enumerate(commands):
        y = int(values[command][::-1], 2)
        if y != evolve(g.top, command[0]):
            raise AssertionError("lost original ray")
        x = y >> (tap(q, 3*i+1)-g.ray)
        reference = upper(q, 3*i+1, 1 << (3*i))
        if ((x ^ reference) & 1) != int(states[i][1].startswith("1")):
            raise AssertionError("head test failed")
    fired = states[-1][1].startswith("1") ^ diagnostic
    socket = int(values[t+3, s.pin-10, 8][::-1], 2)
    if socket != 48+128*(not fired):
        raise AssertionError("incorrect socket")
    first = next((u for u in range(hit+12) if values[u, -2, 4] == "0011"), None)
    if first != (hit if fired else None):
        raise AssertionError(("incorrect alarm", first, hit, fired))
    return Record(mode, t, s.pin, g.polarity, len(prefix), states[-1][1], diagnostic, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for program, q, words in ((PROGRAM, NEAR, ("", "00", "01", "10", "11")),
                              (APPEND, None, ("0", "1"))):
        for word in words:
            for edit in range(1+int(args.diagnostic)):
                print(program.rules, repr(word), replay(program, word[:1], word[1:],
                      origin=q, backend=args.backend, diagnostic=bool(edit)))
    for b in (0, 1):
        print("Full schedule", b, schedule(PROGRAM, tape(args.count, b), 0, NEAR))
    print("Last shared schedule", schedule(PROGRAM, tape(args.count, 1), 1, NEAR))
