"""A live AND of a running parity and a second stream in Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass, replace
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import CLOCK, WORDS, listen
from research.general.lamp_stop.meter_dispatch import selector
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import _inverse

XOR = ("10101101000010101101000", "01000001011101110100010")
CHARGE = ("10000110000", "00100110000")
RESET = "1010110100110000"
PATTERN = (0x10D5E24E, 0x17BD0A48, 0x1C236F6A, 0x11AED8DF)


def slot(p, q, a, b):
    return field(XOR[int(a)]+CHARGE[int(b)])[::-1] + selector(p, q)


def install(p, q, a, b):
    """Each of the four writers acts independently on each slot."""
    data = "".join(slot(*bits) for bits in zip(*map(binary, (p, q, a, b)), strict=True))
    return Row(data, 21, WEST, slot(0, 0, 0, 0))


def picture(j, t):
    k, r = divmod(-j % 20, 4)
    return (PATTERN[r] >> ((t+24*k) % 30)) & 1


def cutoff(n):
    """Public size, independent of whether a slot is actually selected."""
    if n < 0:
        raise ValueError("negative threshold index")
    return 52 + 30*(50+39*n)


@lru_cache(maxsize=8)
def receiver(n):
    """Only the periodic clock and public n enter this western preparation."""
    date = cutoff(n)
    drive = "".join(str(picture(t-date, t)+2*picture(t-date+1, t))
                    for t in range(date))
    stripe = _inverse("10", date, drive)
    wallpaper = "".join(str(picture(j, 0)) for j in range(-date, 21))
    return stripe + wallpaper + field(RESET)[::-1]


def close(row, n):
    """Attach the terminal cap. The source east of 20 moves right by 266."""
    if row.start != 21:
        raise ValueError("expected a parity board")
    return Row(receiver(n)+row.data, -4*cutoff(n)-2, "01", row.right)


@dataclass(frozen=True)
class Pin:
    index: int
    tick: int
    site: int
    carry: int
    active: int


def reference(p, q, a, b, flip=None):
    """Expected timing. This plays no part in constructing a physical row."""
    m = next((k for k in range(len(p)) if p[k] == q[k] == "1"), None)
    if flip is not None and (m is None or not 0 <= flip <= m):
        raise ValueError("intervene only on a reached slot")
    pins = []
    if m is None:
        return None, pins
    total, c = 0, 1
    for k in range(m, -1, -1):
        c ^= int(a[k])
        t = 355+468*(m-k)+12*total
        bit = c & int(b[k])
        pins.append(Pin(k, t, 139+706*k+t, c, bit))
        total += c & (int(b[k]) ^ (k == flip))
    return (42+30*(35+39*m+total)+10*c, c), pins


def verify(p, q, a, b, *, flip=None, threshold=None, backend="auto"):
    """Read only site zero to detect, and separately sample each live gate."""
    row = install(p, q, a, b)
    if threshold is not None:
        if any(x == y == "1" for x, y in zip(p[:threshold], q[:threshold])):
            raise ValueError("a selector occurs before the nominal minimum")
        row = close(row, threshold)
    hit, pins = reference(p, q, a, b, flip)
    if threshold is not None:
        pins = [replace(r, site=r.site+266) for r in pins]
    edit = next(((r.tick, r.site) for r in pins if r.index == flip), None)
    if pins:
        _, raw = sample(row, [(z.tick, z.site, 1) for z in pins], backend, flip=edit)
        if list(map(int, raw)) != [z.active for z in pins]:
            raise AssertionError((raw, pins))
    if threshold is None:
        name, actual, _ = listen(row, 1100+1200*len(a), backend=backend, flip=edit)
        if actual != hit:
            raise AssertionError((actual, hit))
    else:
        date = cutoff(threshold)
        name, _, trace = listen(row, date+512, backend=backend, flip=edit)
        end = trace.find(WORDS[1])
        actual = None if end < 0 else (end+7, 1)
        accept = bool(pins and pins[0].index == threshold and
                      not any(z.active ^ (z.carry and z.index == flip) for z in pins))
        if actual != ((date, 1) if accept else None):
            raise AssertionError((date, actual, accept))
        if any(c != CLOCK[t % 30] for t, c in enumerate(trace[:date])):
            raise AssertionError("clock changed before the nominal date")
        if not accept and "0" in trace[date:]:
            raise AssertionError("checkerboard failed to lock site zero high")
    return name, actual, pins


def main():
    p = ArgumentParser(description=__doc__)
    for arg in ("p", "q", "a", "b"):
        p.add_argument(arg, help="one raw bit per record, nearest first")
    p.add_argument("--flip", type=int, help="diagnostic single-site flip at this AND")
    p.add_argument("--threshold", type=int, help="admit only this selector with zero charges")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    name, hit, pins = verify(a.p, a.q, a.a, a.b, flip=a.flip,
                             threshold=a.threshold, backend=a.backend)
    print(name, "first (last tick, word index)", hit)
    for r in pins:
        print(r)


if __name__ == "__main__":
    main()
