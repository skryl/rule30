"""A physical west-to-east closure on the recurring Queue Flare station."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.motor.landing.motor_landing import INVERSE
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row


def delay(t):
    return 223+209*t


def pad(d):
    return 143*(d//4+1)


@lru_cache(maxsize=16)
def west(d):
    """Prepare the western strip independently of the entire eastern word."""
    if d < 3 or d % 11 != 3:
        raise ValueError("expected a positive closure tick congruent to 3 mod 11")
    start = 9-pad(d)
    raw = "".join(bit(12+i) for i in range(start+d, 11))+"1"
    padding = -len(raw) % 8
    data = bytearray(int(raw[::-1]+"0"*padding, 2).to_bytes(
        (len(raw)+padding)//8, "big"))
    for k in range(d):
        p = 12-39*(k+1)+11-k
        right = int(bit(p))+2*int(bit(p+1))
        for i, byte in enumerate(data):
            data[i] = right = INVERSE[byte | ((right & 3) << 8)]
    suffix = "".join(bit(38+i) for i in range(12-d, 9))
    return bits(int.from_bytes(data, "big") >> padding, len(raw))+suffix


def encode(word, *, deadline=None):
    """Use the ordinary Relay patch unchanged and add a western strip."""
    row = relay.encode(word)
    d = delay(max(0, len(word)-1)) if deadline is None else deadline
    strip = west(d)
    return Row(strip+row.data, row.start-len(strip), row.left, row.right)


def first(samples, pattern, pos):
    return next((i for i, w in enumerate(samples) if w.startswith(pattern, pos)), None)


@dataclass(frozen=True)
class Record:
    backend: str
    depth: int
    pair_writes: int
    first_mark_step: int | None
    transition: str
    misses: int
    sample_pair: int | None
    nine: int | None
    four: int | None
    deadline: int
    diagnostic: bool


def replay(word, diagnostic=False, backend="auto"):
    """Check an ordinary finite cone. The optional edit is a separate run."""
    t = len(word)-1
    m = t//3-1
    if m < 0 or word[:1] not in ("0", "1") or word != relay.tape(m, int(word[0])):
        raise ValueError("expected b01 (101)^m followed by the opposite bit")
    if diagnostic and word[0] == "0":
        raise ValueError("diagnostic requires a generated mark")
    d = delay(t)
    h = d+400  # Includes the later report of the unguarded diagnostic.
    row = encode(word)
    windows = [(u, -2, 17) for u in range(h+1)]
    windows.extend((11*j+z, 155, 1) for j in range(d//11) for z in (10, 11))
    width = 143+43+104*t
    windows.extend((u, 9-143, width) for u in range(t+1))
    windows.extend((t+z, 36+104*t+z, 1) for z in (11, 12))
    windows.sort()
    flip = (t+12, 48+104*t) if diagnostic else None
    mode, raw = sample(row, windows, backend, flip=flip)
    values = dict(zip(windows, raw, strict=True))
    for u in range(t+1):
        if relay.read_prefix(values[u, 9-143, width]) != (m, int(word[0]), u):
            raise AssertionError(("prefix", u))
    states = list(relay.PROGRAM.states(word, t+4))
    mark = next((u for u, (p, q) in enumerate(states) if p == 1 and q.startswith("1")), None)
    writes = sum(states[u][0] == 2 and states[u][1].startswith("1")
                 and states[u+1][1] == states[u][1][1:]+"01" for u in range(t))
    if (writes != m+1 or (word[0] == "0" and (mark is not None or states[t] != states[t+3]))
            or (word[0] == "1" and mark != t+1)):
        raise AssertionError(("source", writes, mark))
    transition = "".join(values[t+z, 36+104*t+z, 1] for z in (11, 12))
    if transition != "10":
        raise AssertionError(("tap", transition))
    station = [values[u, -2, 17] for u in range(h+1)]
    misses = 17+19*t
    for j in range(misses):
        if station[11*j+1][:4] != "0010":
            raise AssertionError(("early pulse", j))
    low = next((j for j in range(d//11)
                if "0" in (values[11*j+10, 155, 1], values[11*j+11, 155, 1])), None)
    nine = first(station, "000010011", 8)
    four = first(station, "0011", 0)
    if mark is None or diagnostic:
        if station[d][8:16] != "00001101":
            raise AssertionError("missing protective socket")
        expected = (None, None)
    else:
        expected = (179+209*t, 205+209*t)
        if low != 19*t-10:
            raise AssertionError(("first low", low))
    if (nine, four) != expected:
        raise AssertionError(("station", nine, four, expected))
    return Record(mode, t, writes, mark, transition, misses, low, nine, four, d, diagnostic)


def collision(m, offset=0, backend="auto"):
    """Move the closure in 11-tick increments around exact coincidence."""
    if offset not in (-1, 0, 1):
        raise ValueError("expected offset -1, 0 or 1")
    word = relay.tape(m, 1)
    t = len(word)-1
    date = 179+209*t
    d = date+11*offset
    row = encode(word, deadline=d)
    _, station = sample(row, [(u, 6, 9) for u in range(date+400)], backend)
    observed = first(station, "000010011", 0)
    if observed != (date if offset > 0 else None):
        raise AssertionError(("cutoff", offset, observed))
    if not offset and station[date] != "000011011":
        raise AssertionError(("changed more than site 11", station[date]))
    return observed, station[date]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for bit_value in (0, 1):
        tape = relay.tape(args.count, bit_value)
        print(tape, replay(tape, backend=args.backend))
    print("single edit", replay(relay.tape(args.count, 1), True, args.backend))
    for step in (-1, 0, 1):
        print("closure offset", step*11, collision(args.count, step, args.backend))
