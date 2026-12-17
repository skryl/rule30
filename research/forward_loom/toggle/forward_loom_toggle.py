"""Trace an alternating carried bit and its autonomous two-cell receiver."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.valve.forward_loom_valve import pad
from research.motor.landing.motor_landing import INVERSE
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row


PERIOD = "".join(bit(47+i) for i in range(143))


def due(t, k):
    return 189 + 209*t + 286*k


@lru_cache(maxsize=16)
def west(d):
    """Solve on the pure plate, independently of the eastern translation."""
    if d < 2 or d % 11 != 2:
        raise ValueError("expected a positive command tick congruent to 2 mod 11")
    start = 9 - pad(d)
    raw = "".join(bit(116+i) for i in range(start+d, 6)) + "00"
    padding = -len(raw) % 8
    data = bytearray(int(raw[::-1]+"0"*padding, 2).to_bytes(
        (len(raw)+padding)//8, "big"))
    for k in range(d):
        p = 116 - 39*(k+1) + 7-k
        right = int(bit(p)) + 2*int(bit(p+1))
        for i, byte in enumerate(data):
            data[i] = right = INVERSE[byte | ((right & 3) << 8)]
    suffix = "".join(bit(38+i) for i in range(8-d, 9))
    return bits(int.from_bytes(data, "big") >> padding, len(raw)) + suffix


def encode(word, j, k):
    """Add j eastern periods and k western timing increments."""
    if min(j, k) < 0:
        raise ValueError("expected nonnegative distances")
    row = relay.encode(word)
    strip = west(due(max(len(word)-1, 0), k))
    return Row(strip + PERIOD*j + row.data, row.start-len(strip), row.left, row.right)


@dataclass(frozen=True)
class Record:
    backend: str
    changes: int
    command: int
    contact: str | None
    edit: str | None
    first_alarm: int | None


def replay(word, j, k, edit=None, backend="auto"):
    """Check a finite light cone. An edit starts a separate diagnostic."""
    t = len(word)-1
    m = t//3-1
    if m < 0 or word[:1] not in ("0", "1") or word != relay.tape(m, int(word[0])):
        raise ValueError("expected b01 (101)^m followed by the opposite bit")
    hit = word[0] == "1"
    if edit is not None and (not hit or j != k or edit not in ("head", "tag")):
        raise ValueError("head and tag edits require a positive source at a tie")
    row = encode(word, j, k)
    d, q = due(t, k), due(t, j)
    count = 8*t + 11*j
    tap = 48 + 104*t + 143*j
    horizon = max(d, q) + 400
    windows = [(u, -2, 4) for u in range(horizon+1)]
    windows.extend([(t+11, tap-1, 1), (t+12, tap, 1), (d, 4, 12)])
    trip = [(t+189+26*i, 8+13*(count-i), 10) for i in range(count+1)
            if t+189+26*i <= d]
    windows.extend(trip)
    windows.sort()
    flip = {"head": (t+12, tap), "tag": (d, 12)}.get(edit)
    mode, observed = sample(row, windows, backend, flip=flip)
    v = dict(zip(windows, observed, strict=True))
    if v[t+11, tap-1, 1] + v[t+12, tap, 1] != "10":
        raise AssertionError("missing prior promoted edge")
    changes = 0
    if hit and edit != "head":
        for i, w in enumerate(trip):
            if int(v[w][::-1], 2) not in ((609,) if i%2 else (49, 817)):
                raise AssertionError(("packet", i, w, v[w]))
        changes = len(trip)-1
    # The window at d is sampled before any tag edit.
    contact = None
    if not hit or j >= k:
        contact = v[d, 4, 12]
        want = (0xad2 if not hit or j > k or edit == "head"
                else 0x612 if j%2 else 0x312)
        if contact != bits(want, 12):
            raise AssertionError(("contact", contact, bits(want, 12)))
    alarm = next((u for u in range(horizon+1) if v[u, -2, 4] == "0011"), None)
    enabled = j < k or (j == k and j%2 == 0)
    expected = q+16 if hit and edit != "head" and enabled != (edit == "tag") else None
    if alarm != expected:
        raise AssertionError(("first alarm", alarm, expected))
    return Record(mode, changes, d, contact, edit, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--east", type=int, default=0)
    parser.add_argument("--west", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b in (0, 1):
        w = relay.tape(args.count, b)
        print(w, replay(w, args.east, args.west, backend=args.backend))
    if args.east == args.west:
        for change in ("head", "tag"):
            print(w, replay(w, args.east, args.west, change, args.backend))
