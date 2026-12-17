"""Independent diagnostics at the generated launch pin.

Keep the receiver pair enabled on all four histories. Inputs to
the comparison runs come from the same ordinary installation.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import (
    CLOCK, COLUMNS, PACKET, SAFE, WRITE, install, tick, verify_safe,
)

PIN_TIME = 1131
PIN = 4
KEY = 0x405F4
FALSE_PACKET = 0x06FB


@dataclass(frozen=True)
class Comparison:
    sender_flipped: bool
    original_pin: int
    supplied_pin: int
    local_hit: int | None
    local_word: int | None
    first: int | None
    lock: int | None


def gate():
    """Check both continuations at every step of the nineteen-bit gate."""
    verify_safe()
    if (KEY ^ 8) % 2048 not in SAFE:
        raise AssertionError("closed key")
    possible = {KEY}
    for t in range(11):
        c = CLOCK >> t & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("early contact")
        possible = {tick(x | b << 19, c) % (1 << 19) for x in possible for b in (0, 1)}
    if any(x % 65536 != PACKET for x in possible):
        raise AssertionError("unqualified output")


def restart(n, edit, backend):
    """Exact periodic tails and full finite patch at tick 1,131."""
    x = install(n, "1")
    b = 41*n
    # For this tick the medium has completed an integral number of
    # temporal periods. The upper blank region has receded 1,131 sites.
    length = PIN_TIME+len(x.data)
    windows = [(t, b, 2) for t in range(PIN_TIME)]
    windows.append((PIN_TIME, b, length+1))
    _, values = sample(x, windows, backend, flip=(WRITE, b+248) if edit else None)
    if "01" in values[:-1] or values[-1][0] != "0":
        raise AssertionError("unexpected early report")
    return Row(values[-1][1:], b+1, x.left)


def replay(n, sender_flipped=False, pin=0, backend="auto"):
    if n < 0 or pin not in (0, 1):
        raise ValueError("expected nonnegative distance and a bit")
    x = restart(n, sender_flipped, backend)
    b = 41*n
    original = x[b+PIN]
    if original != int(sender_flipped):
        raise AssertionError("pin transmission")
    if not sender_flipped and int(x.data[:19][::-1], 2) != KEY:
        raise AssertionError("ordinary key")
    if pin != original:
        x = Row(x.data[:PIN-1]+str(pin)+x.data[PIN:], x.start, x.left)
    windows = {(t, 0, 2) for t in range(200+129*n)}
    windows.update((t, b, 17) for t in range(12))
    windows.update((t, b-41, 12) for t in range(195))
    windows = sorted(windows)
    name, rows = sample(x, windows, backend)
    raw = dict(zip(windows, rows, strict=True))
    first = next((PIN_TIME+t for t in range(200+129*n) if raw[t, 0, 2] == "01"), None)
    local_hit = next((PIN_TIME+t for t in range(12) if raw[t, b, 17][:2] == "01"), None)
    word = int(raw[11, b, 17][1:][::-1], 2) if local_hit is not None else None
    lock = None
    if not sender_flipped and pin:
        if int(x.data[:11][::-1], 2) not in SAFE:
            raise AssertionError("immediate lock")
        lock = PIN_TIME
    elif sender_flipped and not pin:
        if word != FALSE_PACKET:
            raise AssertionError("local contact")
        for t in range(195):
            phase = (t+1) % 13
            older = raw[t, b-41, 12]
            if older[:2] == "01" or int(older[0]) != COLUMNS[0] >> phase & 1:
                raise AssertionError("leak")
            if not phase and int(older[1:][::-1], 2) in SAFE:
                lock = PIN_TIME+t
                break
        if lock is None:
            raise AssertionError("no lock")
    elif sender_flipped:
        lock = 1144
        _, values = sample(x, [(13, b+1, 11)], backend)
        if int(values[0][::-1], 2) not in SAFE:
            raise AssertionError("delayed lock")
    elif word != PACKET:
        raise AssertionError("ordinary packet")
    return name, Comparison(sender_flipped, original, pin, local_hit, word, first, lock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("separation", type=int, nargs="?", default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    gate()
    for edit in (False, True):
        for v in (0, 1):
            print(*replay(args.separation, edit, v, args.backend))
