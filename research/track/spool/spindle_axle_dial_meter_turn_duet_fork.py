"""Observe both halves of a signed-controller and stationary-receiver row."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.lamp_stop import borrow_toggle_fork as receiver
from research.general.lamp_stop import borrow_toggle_write as write
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.overview.hidden_tile import _BACK
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.track.spool import spindle_axle_dial_meter_turn_duet as duet


FLIGHT = 42
REPORT = 3*duet.PERIOD+3
SCRIPT = "H"*1023+"R"+"H"*3072


def source(inputs, k):
    if len(inputs) != 5 or set(inputs)-{"0", "1"}:
        raise ValueError("expected five input bits B G H D L")
    b, g, h, d, l = map(int, inputs)
    raw = duet.board(duet.Data(h, d, l, g, b, 2))
    return Row(raw.data, receiver.rim(k), raw.left, raw.right)


def link(inputs, script, k=0):
    """Full finite input with checkerboard west and a 20-cell eastern tail."""
    return receiver.mount(source(inputs, k), script, k)


@lru_cache(maxsize=None)
def _columns(code, word):
    """Two 24-tick vertical traces in a plate's prepared western part.

    At age t the inverse rays numbered t and t-1 are the fixed sites
    -24 and -23. Number rays westward, with zero at the first ray below
    the plate. At age zero site -23 lies in the supplied boundary pair.
    """
    x = int(f"{word:024b}"[::-1], 2)
    a = b = 0
    for t in reversed(range(24)):
        pair = (code >> (2*t)) & 3
        v = 0
        for i in range(0, 24, 8):
            byte, pair = _BACK[pair][(x >> i) & 255]
            v |= byte << i
        x = v
        a |= x & (1 << t)
        b |= (2*x) & (1 << t) if t else code & 1
    return a.to_bytes(3, "little"), b.to_bytes(3, "little")


def stock(script):
    """Rightmost 288*len(script) cells of the common command stock.

    Concatenate two vertical traces, then use Rule 30's left-permutivity
    on packed time columns. Terminal values cannot reach this prefix.
    The result also works with every continuation of the script.
    """
    if not script:
        return ""
    slots = [_columns(*record)
             for op in write.instructions(script) for record in write.COMMAND[op]]
    a, b = (int.from_bytes(b"".join(col), "little") for col in zip(*slots, strict=True))
    width = 24*len(slots)
    text = bytearray(width)
    for i in reversed(range(width)):
        text[i] = 48+(a & 1)
        a, b = (a >> 1) ^ (a | b), a
    return text.decode("ascii")


def _under(data, ticks, clock):
    """Only retain the rays determined by the given terminal cells."""
    return _inverse(data, ticks, clock)[-len(data):]


@lru_cache(maxsize=2)
def prefix(script, k):
    data = stock(script)+write.toggle._bits(write.toggle.INITIAL[0])
    for t, p, w, x in reversed(contact.CARDS):
        clock = "".join(str((p >> (2*i)) & 3) for i in range(t))
        data = _under(data, t, clock)+f"{x:0{w}b}"[::-1]
    t = receiver.date(k)
    return _under(data[:-1], t, "0"*(t-4)+"3211")+"0"*(2*t-8)


def watch(inputs):
    """The exact cone through the first aligned event.

    Beyond the cone the left side is cropped. The all-time result in
    Lean uses the periodic script, not this finite prefix.
    """
    if len(inputs) != 3:
        raise ValueError("expected three bits B G H")
    east = source(inputs+"11", FLIGHT)
    patch = prefix(SCRIPT[:1025], FLIGHT)
    row = Row(patch+east.data, east.start-len(patch), "0", east.right)
    if row.start > write.SITE-REPORT:
        raise AssertionError("detector cone truncated")
    return row


class Visit(NamedTuple):
    engine: str
    written: int
    landed: int
    stored: int
    registers: tuple[duet.Data, ...]
    first_hit: int | None


def replay(inputs, *, flip=None, backend="auto"):
    """Observe the first three controller returns and every alarm tick."""
    x = watch(inputs)
    t, a = receiver.date(FLIGHT), receiver.rim(FLIGHT)
    windows = [(8, a, 1), (t, 7, 1), (t+contact.DELAY, write.toggle.REGISTER, 1)]
    windows.extend((j*duet.PERIOD, j*duet.PERIOD+a, 7) for j in (1, 2, 3))
    if flip is not None:
        if not 8 <= flip <= t:
            raise ValueError("diagnostic age must be between write and contact")
        flip = flip, 7+t-flip
    name, (written, landed, stored, *raw) = sample(x, windows, backend=backend, flip=flip)
    _, hit = first(x, write.WORD, REPORT, site=write.SITE, backend=backend, flip=flip)
    return Visit(name, int(written), int(landed), int(stored), tuple(map(duet.decode, raw)), hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", help="three bits B G H (D=L=1)")
    parser.add_argument("--flip", type=int, help="separate sign edit at any age 8..98")
    args = parser.parse_args()
    for value in args.inputs:
        print(value, replay(value, flip=args.flip))
