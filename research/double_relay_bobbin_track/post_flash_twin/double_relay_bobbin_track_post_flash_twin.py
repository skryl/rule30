"""Equal-time, opposite payloads on the two Penta Bridge inputs."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache, lru_cache

from research.double_relay_bobbin_track.post_flash.double_relay_bobbin_track_post_flash import observed
from research.double_relay_bobbin_track.post_flash_age.double_relay_bobbin_track_post_flash_age import site
from research.flare.first.flare_first import bit, packed as bits, step
from research.flare.inverter.flare_inverter import back, past
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import TICK, packed, source
from research.general.rule30.rule30 import Row

CONTACT = (2776, 233702)
MOUTH = 229315
FIRST = 465778
START = 230926


def alignment(t):
    d = (16 * t + 14) // 13
    return 2 * (d + (4 * t + 11 - d % 11) % 11)


def launch(b, tail="0"):
    """A 12-cell guard at site 9 with any continuation after the bit."""
    return Row(bits(376, 12) + str(int(bool(b))), 9,
               "".join(str(bit(46 - i)) for i in range(143)), tail)


def fronts(b):
    """Regenerate every row in the Twin.lean certificate."""
    a = {376 + (int(bool(b)) << 12)}
    out = []
    for t in range(38):
        out.append(sorted(a))
        p = 47 + 39 * t - max(0, t - 11) // 2
        move = max(0, t - 11) % 2
        assert all(move or bit(p - 1) or (v & 1) == bit(p) for v in a)
        west = bit(p - 2) | 2 * bit(p - 1)
        a = {(step(west + 4 * v + high * (1 << 15)) >> (1 - move)) & 8191
             for v in a for high in (0, 1)}
    assert all(v % 16 != 8 for v in out[11])
    assert {v % 1024 for v in out[37]} == {320 if b else 800}
    return out


def build(z, t):
    """Mount at appointment t. Only the two strictly earlier rays are used."""
    if t < 0 or z < 0:
        raise ValueError("negative time or packed row")
    port = 21 + 13 * alignment(t)
    v, w = past(z, t)
    western = bytearray()

    @lru_cache(maxsize=143)
    def clock(p):
        raw = "".join(str(bit(p + 40 * u)) for u in range(143))
        return int((raw * ((t + 142) // 143))[:t][::-1], 2)

    for d in range(1, 31 * t + 13):
        target = (376 >> (12 - d)) & 1 if d <= 12 else bit(59 - d)
        v, w = back(v, w, target, t), v
        western.append(48 + ((v & 1) if t else target))
        j = port - t - d
        if (d >= 14 and v == clock((38 + j) % 143)
                and w == clock((39 + j) % 143)):
            break
    left = "".join(str(bit(38 + j - 1 - i)) for i in range(143))
    return Row(western[::-1].decode("ascii") + f"{z:b}"[::-1], j, left)


@cache
def plate():
    """The western part is fixed once, irrespective of the chosen input."""
    x = build(packed("10"), TICK)
    return Row(x.data[:START - x.start], x.start, x.left)


def bridge(word):
    x = plate()
    return Row(x.data + bits(source(word), 29), x.start, x.left)


def update(parity, register, u, v, data):
    """One stop. The clock restarts from zero at any accepted wake."""
    return parity ^ 1, register if u or v else data ^ parity


@dataclass(frozen=True)
class Receipt:
    wake: int | None
    writes: tuple
    result: int


def walk(row, cut, patience, stops, *, backend="auto", flip=None, initial=0):
    """Wake at four stationary cells. Then sample one moving site."""
    if min(cut, patience, stops) < 0:
        raise ValueError("negative count")
    windows = [(t, -5, 8) for t in range(cut, cut + patience + 1)]
    _, values = sample(row, windows, backend, flip=flip)
    wake = next((t for (t, _, _), w in zip(windows, values, strict=True)
                 if observed(int(w[::-1], 2))), None)
    if wake is None or not stops:
        return Receipt(wake, (), initial)
    windows = [(wake + u, site(u), 1) for m in range(stops)
               for u in (25 * m, 25 * m + 1, 25 * m + 10)]
    _, values = sample(row, windows, backend, flip=flip)
    parity, register, hits = 0, initial, []
    for m, raw in enumerate(zip(values[::3], values[1::3], values[2::3], strict=True)):
        parity, register = update(parity, register, *map(int, raw))
        if raw[0] == raw[1] == "0":
            hits.append((m, register))
    return Receipt(wake, tuple(hits), register)


def check(word, edit=False, *, full=False, backend="auto"):
    """Read raw profile and generated contact. Optionally scan the full movie."""
    x = bridge(word)
    b = int(word[1]) ^ edit
    flip = CONTACT if edit else None
    windows = [(*CONTACT, 1), (TICK, MOUTH - 12, 13)]
    if full:
        first, second = windows
        windows = [(t, -5, 8) for t in range(FIRST + 2)]
        windows.insert(CONTACT[0], first)
        windows.insert(TICK + 1, second)
        windows += [(FIRST + 26 * m + 10, 2 - 13 * m, 1) for m in range(32)]
    mode, raw = sample(x, windows, backend, flip=flip)
    if full:
        raw = [raw.pop(CONTACT[0]), raw.pop(TICK)] + raw
    assert raw[:2] == [word[1], bits(376, 12) + str(b)]
    if not full:
        return mode, raw[:2], None
    events = [t for t, w in enumerate(raw[2:-32]) if observed(int(w[::-1], 2))]
    assert events == [FIRST + 1]
    assert raw[-32:] == [str(b ^ (m % 2)) for m in range(32)]
    out = walk(x, FIRST + 192, 185, 400, backend=backend, flip=flip, initial=1 - b)
    assert out.writes[-1] == (out.wake - FIRST, b)
    return mode, raw[:2], out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("western support starts at", plate().start, flush=True)
    for word in ("10", "01"):
        for edit in (False, True):
            mode, raw, out = check(word, edit, full=args.full, backend=args.backend)
            print(mode, word, "flip" if edit else "ordinary", *raw,
                  (out.wake, len(out.writes), out.writes[-1]) if out else "", flush=True)
