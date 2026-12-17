"""One physical address handoff every 16 ticks on two fixed backgrounds."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WIDTH = 24
TICKS = 16
PERIOD = 1784
DOCK = 938
PAD = 0x2B6F76


def _tick(w):
    return w ^ (w >> 1 | w >> 2)


def _advance(w, t):
    for _ in range(t):
        w = _tick(w)
    return w


def _word(w, size):
    """Read a packed word in increasing physical order."""
    return f"{w:0{size}b}"[::-1]


def _pair(data):
    if len(binary(data)) != 2:
        raise ValueError("supply each pair as AB")
    return int(data[0]), int(data[1])


def code(data):
    a, b = _pair(data)
    return (0xCA21D9 if a else 0xE4911B) ^ (32 * b)


@lru_cache(maxsize=1)
def background():
    """Rebuild the returning default field. Strings point outwards."""
    seen = {}
    state = PAD
    bits = [f"{PAD:024b}"]
    while state not in seen:
        if len(seen) > DOCK + PERIOD:
            raise AssertionError("default field failed to close")
        seen[state] = len(seen)
        bit = (_advance(state << 1, TICKS) ^ (state >> (WIDTH - 1))) & 1
        state = (state << 1 | bit) & 0xFFFFFFFF
        bits.append(str(bit))
    if (seen[state] + WIDTH, len(seen) - seen[state]) != (DOCK, PERIOD):
        raise AssertionError("unexpected default period")
    text = "".join(bits)
    return text[:DOCK], text[DOCK:]


def _inverse(high, byte):
    """Invert one tick over eight sites from right to left."""
    low = 0
    for j in reversed(range(8)):
        bit = (byte >> j & 1) ^ int(high != 0)
        low = low << 1 | bit
        high = (high << 1 | bit) & 3
    return low


_INVERSE = tuple(bytes(_inverse(k, v) for v in range(256)) for k in range(4))


def _prepend(card, target):
    # The evolution above the target can use a blank address and exterior.
    # The proved guard makes every other choice give the same target.
    state = code(card)
    drive = []
    for _ in range(TICKS):
        drive.append(state & 3)
        state = _tick(state)
    for high in reversed(drive):
        for i, v in enumerate(target):
            old = _INVERSE[high][v]
            target[i] = old
            high = old & 3
    return bytearray(code(card).to_bytes(3, "big")) + target


@lru_cache(maxsize=32)
def _field(cards):
    # Six spare cells round the proven patch bound up to whole bytes.
    size = 1008 + PERIOD * len(cards)
    amount = size - WIDTH * len(cards)
    dock, ring = background()
    raw = (dock + ring * (amount // PERIOD + 1))[:amount]
    data = bytearray(int(raw, 2).to_bytes(amount // 8, "big"))
    for card in reversed(cards):
        data = _prepend(card, data)
    phase = (size - DOCK) % PERIOD
    return _word(int.from_bytes(data, "big"), size), ring[phase:] + ring[:phase]


def seed(address, cards):
    """Encode AB records, then supply 01 indefinitely."""
    if address not in (0, 1):
        raise ValueError("address must be 0 or 1")
    data, left = _field(tuple(cards))
    return Row(data + f"0{int(address)}", -len(data), left)


@dataclass(frozen=True)
class Event:
    index: int
    tick: int
    site_b: int
    address: int
    old: str
    written: str
    sent: int


def replay(address, cards, extra=4, *, backend="auto", flip=None):
    """Read ordinary Rule 30. A separate diagnostic may flip one site.

    flip=(record, field) uses A, B or P for a post-write change, or
    'early' for a change of the address just before the write. Sampling
    at the edit tick always precedes the diagnostic change.
    """
    cards = tuple(cards)
    count = len(cards) + extra
    if extra < 0 or count <= 0:
        raise ValueError("need a positive number of records and nonnegative padding")
    row = seed(address, cards)
    edit = None
    if flip is not None:
        i, which = flip
        if i not in range(count) or which not in ("A", "B", "P", "early"):
            raise ValueError("expected a record index and A, B, P or early")
        t = TICKS * i + (11 if which == "early" else 12)
        edit = t, -8 * i - {"A": 5, "B": 7, "P": 6, "early": 6}[which]
    checks = []
    log = []
    p = int(address)
    for i in range(count):
        t, j = TICKS * i, -8 * i
        a, b = _pair(cards[i]) if i < len(cards) else (0, 1)
        card = code(cards[i]) if i < len(cards) else PAD
        checks.extend([
            (t, j - WIDTH, _word(card, WIDTH) + f"0{p}"),
            (t + 9, j - 10, str(b)),
            (t + 9, j - 8, str(a)),
            (t + 11, j - 13, _word(30 + 16 * b + 128 * p + 512 * (1 - a), 10)),
        ])
        p ^= int(flip == (i, "early"))
        u, v = a ^ (1 - p), b ^ p
        checks.append((t + 12, j - 12, f"10001{v}{p}{u}"))
        sent = (u ^ int(flip == (i, "A")), v ^ int(flip == (i, "B")))[p ^ int(flip == (i, "P"))]
        checks.append((t + TICKS, j - 8, f"0{sent}"))
        log.append(Event(i, t + 12, j - 7, p, f"{a}{b}", f"{u}{v}", sent))
        p = sent
    used, raw = sample(row, [(t, j, len(s)) for t, j, s in checks], backend, flip=edit)
    for (t, j, expected), actual in zip(checks, raw):
        if expected != actual:
            raise AssertionError((t, j, expected, actual))
    return used, log


RETURN = 262144


def parallel(flip=None, *, backend="auto"):
    """Replay 11 01 at the first launch and again alongside new writes.

    An optional diagnostic changes one site in the returning first triple.
    The output contains (tick, site, raw string) for both observations.
    """
    if flip not in (None, "A", "P", "B"):
        raise ValueError("expected A, P or B")
    edit = None if flip is None else (RETURN + 12, RETURN - {"A": 5, "P": 6, "B": 7}[flip])
    windows = []
    for delay in (0, RETURN):
        for i in range(2):
            for dt, width in ((12, 8), (16, 2)):
                tick = delay + TICKS*i + dt
                site = tick - WIDTH*(i+1)
                windows.append((tick, site, width))
                if delay:
                    windows.append((tick, site - WIDTH*(RETURN // TICKS), width))
    used, bits = sample(seed(0, ("11", "01")), windows, backend, flip=edit)
    return used, [(t, j, w) for (t, j, _), w in zip(windows, bits)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, choices=(0, 1))
    parser.add_argument("pairs", nargs="*", help="each record in AB order")
    parser.add_argument("--extra", type=int, default=4, help="number of automatic 01 records")
    parser.add_argument("--flip", nargs=2, metavar=("INDEX", "FIELD"),
                        help="diagnostic only, FIELD is A, B, P or early")
    args = parser.parse_args()
    try:
        flip = (int(args.flip[0]), args.flip[1]) if args.flip else None
        used, records = replay(args.address, args.pairs, args.extra, flip=flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(used, "diagnostic" if flip else "ordinary")
    print("record  tick  site B  address  old  written  next")
    for e in records:
        print(f"{e.index:6} {e.tick:5} {e.site_b:7} {e.address:8} {e.old:>4} {e.written:>8} {e.sent:5}")
