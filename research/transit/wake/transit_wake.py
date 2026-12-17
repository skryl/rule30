"""The protected left-moving register and a phase-to-register compiler."""

from dataclasses import dataclass
from functools import cache

from research.transit.sense.transit_sense import advance, source
from research.transit.west.transit_west import (Script, bits, check, compute, digits, first, inverse, pulses,
                          wall)


@cache
def boundary() -> tuple[int, ...]:
    return tuple(int(digits(wall(s, -2, 2))[::-1], 2) for s in range(4))


def wake(x: int, t: int, width: int, carrier: bool) -> int:
    """Bit j is site j−t at tick t. Keep the shape's left half-line implicit."""
    z = (x << 2) | (boundary()[t % 4] if carrier else 0)
    return (z ^ (z >> 1 | z >> 2)) & ((1 << width)-1)


def first_change(y: int, z: int) -> int | None:
    x = y ^ z
    return (x & -x).bit_length()-1 if x else None


@dataclass(frozen=True)
class Calibration:
    rows: tuple[int, ...]
    taps: tuple[int, ...]
    locks: tuple[int, ...]
    unit: int

    def read(self, t: int) -> int:
        return sum((self.rows[t] >> j & 1) << i for i, j in enumerate(self.taps))

    def chosen(self, s: int, low: int) -> int:
        """The earliest calibrated phase with the desired low register."""
        mask = (1 << (len(self.taps)-1))-1
        start = max(self.locks)
        for t in range(start, start+self.unit*(mask+1)):
            if (t-s) % self.unit == 0 and self.read(t) & mask == low:
                return t
        raise ValueError("low word does not fit")


@cache
def calibrate(carrier: bool = False) -> Calibration:
    width, ticks, levels, unit = (192, 512, 2, 4) if carrier else (448, 1536, 4, 1)
    rows = [0 if carrier else 1]
    for t in range(ticks):
        rows.append(wake(rows[-1], t, width, carrier))
    taps, locks = [], []
    for i in range(levels):
        p = unit << i
        for t in range(ticks-2*p):
            j = first_change(rows[t], rows[t+p])
            if j is not None and first_change(rows[t+p], rows[t+2*p]) == j:
                taps.append(j)
                locks.append(t)
                break
        else:
            raise RuntimeError("increase the calibration width or time")
    return Calibration(tuple(rows), tuple(taps), tuple(locks), unit)


def inspect(samples: list[int]) -> int:
    """Recover the cell d sites to the left from a stationary pair over d+1 ticks."""
    if not samples:
        raise ValueError("need at least one observation")
    while len(samples) > 1:
        samples = [((a & 1) << 1) | ((b & 1) ^ int(bool(a)))
                   for a, b in zip(samples, samples[1:])]
    return samples[0] & 1


def replay_blank(backend: str = "auto") -> str:
    """Verify the stationary reader and every protected update in a late window."""
    c = calibrate()
    t = max(max(c.locks)+24, max(c.taps))
    x = 1 << (4*t)
    seed = bits(x, 6*t+8)
    queries = []
    for u in range(t, t+64):
        queries.append((u, 4*t-2*u, 448, c.rows[u]))
    samples = []
    for u in range(2*t+1):
        if u >= t:
            pair = x >> (4*t-u) & 3
            samples.append(pair)
            queries.append((u, 4*t-u, 2, pair))
        x = advance(x, 1)
    for j in c.taps:
        if inspect(samples[:t-j+1]) != c.rows[t] >> j & 1:
            raise RuntimeError("pair failed to recover the protected bit")
    return check(seed, queries, backend)


@dataclass(frozen=True)
class Receiver:
    arrival: int
    far: int
    cut: int
    end: int
    slot: int
    low: int
    script: Script
    reference: int
    inputs: str


def compile_receiver(x: int, y: int, limit: int, low: int, w: Script = (),
                     level: int = 1) -> Receiver:
    """One receiver for both literal suffixes, with the specified lower word."""
    c = calibrate(True)
    if not 0 <= level < len(c.taps) or not 0 <= low < 1 << level:
        raise ValueError("unsupported level or low word")
    j = c.taps[level]
    n, far, ref = first(x, y, limit)
    script = ((ref, 6),) + w
    gates = pulses(script, n)[:-7]
    end = n+len(gates)+7
    # At slot zero no lower tap is used. Its value at release is overwritten.
    t = c.chosen(end, low) if level else c.locks[0]+(end-c.locks[0]) % 4
    left = 28*(n+end+2)
    target = wall(end, -left, left)
    target.extend(c.rows[t] >> k & 1 for k in range(j))
    for _ in range(7):
        target = inverse(target, 0, 0)
    if any(target[-14:]):
        raise RuntimeError("scratch space failed to clear backwards")
    target = target[:-14]
    for code in reversed(gates):
        target = inverse(target, int(code) & 1, int(code) >> 1)
    target.extend([0]*(14-far))
    src, history = x, []
    for _ in range(n):
        history.append((src & 1, src >> 1 & 1))
        src = advance(src, 1)
    for a, b in reversed(history):
        target = inverse(target, a, b)[:-2]
    cut = j-2*n-far
    if len(target) != left+cut or target[:56] != wall(0, -left, 56):
        raise RuntimeError("wrong origin or tail")
    return Receiver(n, far, cut, end, j, low, script, t, digits(target))


def replay(p: Receiver, suffix: int, bit: int, backend: str = "auto",
           horizon: int = 96) -> str:
    """Replay every pulse, gate, return site and subsequent register update."""
    c = calibrate(True)
    j, n, v = p.slot, p.arrival, bit ^ p.script[0][0]
    end = p.end+horizon
    if p.reference+horizon >= len(c.rows):
        raise ValueError("readout exceeds the calibrated example")
    origin = len(p.inputs)-p.cut
    extra = max(0, 2*end+32-origin)
    pre = digits(wall(0, -origin-extra, extra)) + p.inputs
    origin += extra
    size = max(2, suffix.bit_length())
    seed = pre + bits(suffix, size) + "0"*(2*end+32)
    qs = [(t, len(pre), size, advance(suffix, t)) for t in (0, n, p.end, end)]
    for off, code in enumerate(pulses(p.script, n)[:-7]):
        qs.append((n+off, origin+j-16-2*(n+off), 2, int(code)))
    for k in range(len(p.script)+1):
        t = n+16*k
        qs.append((t, origin+j-14-2*t, 15, compute(p.script[:k], v) << 14))
    b = compute(p.script, v)
    inv = (c.rows[p.reference] >> j & 1) ^ b
    for off in range(horizon+1):
        t = p.end+off
        raw = c.rows[p.reference+off] ^ (inv << j)
        qs.append((t, origin-2*t, j+1, raw & ((2 << j)-1)))
    return check(seed, qs, backend)


def demo(backend: str = "auto") -> None:
    for carrier in (False, True):
        c = calibrate(carrier)
        print(f"carrier={carrier}  taps={c.taps}  locks={c.locks}")
    print(f"stationary buffer matched via {replay_blank(backend)}")
    src = source(9)
    x, y = src.phases[256], src.phases[769]
    for low in (0, 1):
        r = compile_receiver(x, y, 1024, low)
        for bit, suffix in enumerate((x, y)):
            name = replay(r, suffix, bit, backend)
            print(f"{name}  release={r.end}  ray={r.slot}  low={low}  decision={bit}")


if __name__ == "__main__":
    demo()
