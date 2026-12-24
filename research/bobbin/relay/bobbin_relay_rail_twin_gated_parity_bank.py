"""Read and test a gated pulse count on a direct Rule 30 orbit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity as parity
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_head as head
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_return as pair
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PLATE = 0x8F30A5C72ACE6E2E2DA045E15555555555555555555F68C349EAE1
PULSE = "212012121212020"


def extent(n):
    if n < 0:
        raise ValueError("negative width")
    k, quotient = 0, 348
    for m in range(n):
        if quotient % 2:
            k += 1 << m
            quotient += 22939
        quotient //= 2
    return k + (1 << n)


def launch(k, m, phase, c, *, backend="auto"):
    raw = pair.launch(k, m, phase, 1, c, backend=backend)
    return Row(f"{PLATE:0216b}" + raw.data[51:], -1123, "10")


def initial(n, i, j, c, *, backend="auto"):
    if not 0 <= max(i, j) < (1 << n) or min(i, j) < 0:
        raise ValueError("counts do not fit")
    return launch(*pair.scale(extent(n), i, j), c, backend=backend)


def seed(width):
    if width < 132:
        raise ValueError("need the complete gate")
    west = int("01" * ((width+1)//2), 2)
    west = west & ~((1 << 51)-1) | parity.PHASE[0]
    return west & ~(1023 << 122) | (int("1000111100", 2) << 122)


def drive(x, s, mask):
    for t in s:
        x = (x ^ ((x << 1) | (x << 2) | (0, 1, 3)[int(t)])) & mask
    return x


@lru_cache(maxsize=16)
def taps(n):
    """Locate the first change at each rank. Expand the search if necessary."""
    if n < 0:
        raise ValueError("negative width")
    width = max(192, 132+4*n)
    while True:
        x = start = seed(width)
        mask = (1 << width)-1
        out = []
        for i in range(1, 1 + (1 << (n-1)) if n else 1):
            x = drive(x, PULSE, mask)
            if i == 1 << len(out):
                delta = start ^ x
                if not delta:
                    break
                out.append((delta & -delta).bit_length()-1)
        if len(out) == n:
            return tuple(out)
        width *= 2


@lru_cache(maxsize=8)
def clock(n):
    width = max(132, max(taps(n), default=0)+1)
    mask = (1 << width)-1
    x = seed(width)
    states = []
    for _ in range(1 << n):
        states.append(x)
        x = drive(x, PULSE, mask)
    return mask, states


@lru_cache(maxsize=2048)
def calibration(m, d):
    q = taps(m+1)[-1]
    mask, xs = clock(m+1)
    return tuple((drive(x, "0"*(28+d), mask) >> q) & 1 for x in xs[:1 << m])


def decode(pins, d):
    """An external triangular calibration, given n actual bits, with no time origin."""
    if not 0 <= d <= 33:
        raise ValueError("outside the common read interval")
    value = 0
    for m, bit in enumerate(pins):
        if bit not in (0, 1):
            raise ValueError("invalid digit")
        zero = calibration(m, d)[value] if m else 0
        value |= (bit ^ zero) << m
    return value


class Report(NamedTuple):
    backend: str
    tick: int
    cursor: int
    changed: int
    marker: int
    delay: int
    writes: tuple


def demo(k, c, *, backend="auto"):
    """Three-stage finite test. B=1026, i=k+1, j=72-k, so the debit gives k."""
    if not 0 <= k < 64:
        raise ValueError("expected a six-bit count")
    return launch(3, 0, 7+k, c, backend=backend)


def observe(row, n, budget, *, backend="auto"):
    """Direct forward samples. Search the local cursor trace before reading other rays."""
    taps_n = taps(n)
    top = max(140, max(taps_n, default=0) + 1)
    qs = [(t, t-908-top, top-19) for t in range(budget+34)]
    engine, data = sample(row, qs, backend)
    out = head.packet(((q[1], w) for q, w in zip(qs, data)), -951)
    if out is None or out[0] > budget:
        raise ValueError("no complete report in this segment")
    t, z, p, c, gates = out

    def bit(tick, q):
        return int(data[tick][top-q])

    def face(d):
        a = z-qs[t+d][1]
        return data[t+d][a:a+4]

    wait = next(d for d in range(6) if face(d) == "0010")
    if face(wait+2) != "0000" or face(wait+4)[:2] != "01":
        raise AssertionError("missing local repair")

    readings = set()
    for d in range(34):
        pins = [p] + [bit(t+d, q) for q in taps_n[1:]]
        readings.add(decode(pins[:n], d))
    if len(readings) != 1:
        raise AssertionError("readings disagree")
    changed, = readings
    if n >= 3:
        h, u = changed >> 1 & 1, changed >> 2 & 1
        got = [tuple(bit(t+d, q) for q in (122, 123, 124)) for d in (16, 17, 19)]
        want = [(p, p ^ h, p ^ u), (1-p, h, u ^ ((1-p) & h)),
                (1-p, 1-h, u ^ (p & (1-h)))]
        if got != want:
            raise AssertionError((got, want))

    # Compare paired blocks beginning at the activation of the pulse train.
    writes = []
    for m, q in enumerate(taps_n[1:], start=1):
        span = 15 << m
        if 28+2*span > t-28:
            break
        witness = next(r for r in range(28, 28+span) if not bit(r, q-1))
        commands = []
        for r in (witness, witness+span):
            b = bit(r, q)
            if bit(r, q-1) or (bit(r, q+1) ^ bit(r+1, q+1)) != b:
                raise AssertionError("physical command mismatch")
            commands.append(b)
        if sum(commands) != 1:
            raise AssertionError("missing complementary action")
        writes.append((q, witness, commands[0]))
    return Report(engine, t, z, changed, c, wait, tuple(writes))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all 64 compact counts with either marker")
    args = parser.parse_args()
    values = range(64) if args.full else (0, 1, 2, 3, 47, 63)
    runs = 0
    for i in values:
        for c in range(2):
            hit = observe(demo(i, c), 6, 17400)
            if (hit.changed, hit.marker) != (i, c):
                raise AssertionError((i, c, hit))
            runs += 1
            if i in (0, 1, 2, 3, 47, 63):
                print(i, c, hit, flush=True)
    print(runs, "runs,", runs*34, "simultaneous readings,", runs*5, "write pairs")


if __name__ == "__main__":
    main()
