"""A Queue promotion controls two NOR inputs under ordinary Rule 30.

The fixed detector checks sites -2 through 1 on every tick. The
optional diagnostic changes just the moving Queue tap at promotion.
A separate reader recovers the source during a prepared prefix.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT, inverse
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("", "", "0101", "1"))
HEADER = int("".join(PROGRAM.rules)[::-1], 2)
LOW = 0x16C78
LO = -134


def tape(m, b):
    if m < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative m and a bit")
    return "100"+str(int(b))+"1010"*(m+1)+"1"


def wire(word):
    return word if len(word) < 9 else word[-1]+word[3]


def delay(word):
    return 0 if len(word) < 9 else len(word)-1


def upper(word):
    return evolve(0x5668, 2*(launch(0, word) % 32))


def destination(t, word):
    wall = "".join(bit(47+i-104*t) for i in range(104*t))
    return wall+f"{(upper(word) << 18) | LOW:033b}"[::-1]


def encode(word):
    """A total map with a correctness theorem on a restricted class."""
    binary(word)
    t = delay(word)
    bits = destination(t, wire(word))
    for _ in range(t):
        bits = inverse(bits)
    return Row(bits+"0", 9, LEFT)


@lru_cache(maxsize=32)
def _prediction(m, b):
    return encode(tape(m, b))


def read_prefix(bits):
    """Observe from -134 onward. Return m, b, age without a clock.

    Increase the available interval if no candidate fits. A row
    of the promised family has a witness using a finite interval.
    """
    binary(bits)
    m = 0
    while True:
        d = 4*(m+2)
        if 2*(41+103*d+144)-LO >= len(bits):
            raise ValueError("no matching candidate in the supplied window")
        for u in range(d+1):
            r = 41+103*d+u
            w = 2*(r+144)+1-LO
            if w > len(bits):
                break
            i = r-LO
            # Fast rejections are necessary parts of the row comparison.
            if bits[i] != "1" or "1" in bits[i+1:w]:
                continue
            for b in (0, 1):
                x = _prediction(m, b)
                raw = int(cone(x, LO-u, LO+w+u)[::-1], 2)
                if (evolve(raw, u) & ((1 << w)-1)) == int(bits[:w][::-1], 2):
                    return m, b, u
        m += 1


def supported(word):
    if len(word) < 9:
        return len(word) <= 1 or word == "10" or word.startswith("11")
    m = delay(word)//4-2
    return word == tape(m, int(word[3]))


@dataclass(frozen=True)
class Record:
    backend: str
    prefix: int
    four_writes: int
    first_mark_step: int | None
    promotion: int | None
    tap: int | None
    before_change: int | None
    contacts: tuple[str, ...]
    first_alarm: int | None
    diagnostic: bool


def replay(word, diagnostic=False, backend="auto"):
    """Check the promised families, or explicitly replay the miss on 01."""
    binary(word)
    if not supported(word) and word != "01":
        raise ValueError("outside the tested family")
    row = encode(word)
    t = delay(word)
    a = 9+104*t
    m = t//4-2
    s = wire(word)
    pair = s.startswith("1") and len(s) >= 2
    if diagnostic and not pair:
        raise ValueError("the one-cell diagnostic needs a promoted bit")
    states = list(PROGRAM.states(word, t+10))
    writes = sum(p == 2 and v.startswith("1") for p, v in states[:t])
    mark = next((u for u, (p, v) in enumerate(states)
                 if p == 1 and v.startswith("1")), None)
    suffix = states[t][1]
    if t and (writes != m+1 or suffix != "1"+"1"*int(word[3])+"0101"*(m+1)):
        raise AssertionError("prior appends do not produce the promoted tape")
    if t and mark is None and states[t] != states[t+4]:
        raise AssertionError("missing recurrent four-symbol writes")
    if s.startswith("1") and launch(3, states[t+1][1]) != launch(0, suffix)+1:
        raise AssertionError("wrong promotion time")
    top = upper(suffix)
    if (evolve(top, 1) >> 10 != HEADER or evolve(top, 32) ^ top != 1
            or evolve(top, 2) >> 9 != top >> 9 or top != upper(s)):
        raise AssertionError("broken raw Queue header or tap")
    positive = s.startswith("11") ^ diagnostic
    hit = 128+209*t
    horizon = hit+11
    windows = [(u, -2, 4) for u in range(horizon+1)]
    windows.extend(((t, 9, 104*t+33), (t+1, a+19, 15), (t+2, a+20, 15)))
    contacts = [(t+11*j+10, a, 10) for j in range(9 if positive else 12)]
    windows.extend(contacts)
    windows.sort()
    edit = (t+2, a+20) if diagnostic else None
    mode, raw = sample(row, windows, backend, flip=edit)
    values = dict(zip(windows, raw, strict=True))
    if values[t, 9, 104*t+33] != destination(t, suffix):
        raise AssertionError("wrong physical beginning of the moving Queue")
    for h in (1, 2):
        if int(values[t+h, a+18+h, 15][::-1], 2) != evolve(top, h):
            raise AssertionError("wrong physical tap ray")
    before = int(values[t+2, a+20, 15][0]) if pair else None
    if pair and (before == int(s[1]) or values[t+1, a+19, 15][0] != s[1]):
        raise AssertionError("physical tap did not change as required")
    pins = tuple(values[w][8:] for w in contacts)
    want = ("11",)*2+("01",)*6+("00",) if positive else ("11",)*12
    if pins != want or any(values[w][:8] != "11010011" for w in contacts):
        raise AssertionError(("wrong contacts", pins))
    first = next((u for u in range(horizon+1) if values[u, -2, 4] == "0011"), None)
    if first != (hit if positive else None):
        raise AssertionError(("wrong detector response", first, positive))
    if word != "01" and mark != (t+1 if s.startswith("11") else None):
        raise AssertionError("source mark mismatch")
    return Record(mode, t, writes, mark, t+2 if pair else None,
                  a+20 if pair else None, before, pins, first, diagnostic)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in ("", "0", "1", "10", "11", tape(args.count, 0), tape(args.count, 1)):
        record = replay(word, backend=args.backend)
        print(repr(word), record)
        if args.diagnostic and record.promotion is not None:
            print("single change", replay(word, True, args.backend))
    print("excluded input", "01", replay("01", backend=args.backend))
