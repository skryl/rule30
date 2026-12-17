"""Right-moving two-bit instructions and scripts on one Rule 30 orbit."""

from research import REPO_ROOT
from collections.abc import Iterable, Sequence
from functools import cache
from pathlib import Path
from subprocess import run

ROOT = REPO_ROOT
WALL = ROOT / "Rule30/TransitSyncCheck.lean"
WIDTH = 6144
START = 8172
DISTANCE = 196608


def five(x: int) -> int:
    """One beat, bit i at ray j+i."""
    for _ in range(5):
        x ^= x >> 1 | x >> 2
    return x


def instruction(x: int) -> int:
    """Infer the three toggle bits from two test data words."""
    program = x & ~3
    zero = five(program)
    one = five(program | 2)
    return (zero >> 1 & 1) | (zero & 1) << 1 | (one & 1) << 2


def apply(q: int, data: int) -> int:
    a = data >> 1 & 1
    return data ^ ((q & 1) << 1) ^ (q >> (1+a) & 1)


def shear(q: int) -> int:
    return (q >> 1 ^ q >> 2) & 1


@cache
def wall() -> tuple[int, ...]:
    mask = (1 << WIDTH) - 1
    x = 1
    phases = []
    for t in range(START+16):
        if t >= START:
            phases.append(x)
        x = (x << 2 ^ (x << 1 | x)) & mask
    if x != phases[0] or f"0x{phases[0]:x}\n" not in WALL.read_text():
        raise RuntimeError("synchronized strip mismatch")
    return tuple(phases)


def coverage(native: Sequence[int] | None = None) -> int:
    """Use 32 adjacent pairs on the single-bit orbit, one per diagonal class."""
    phases = wall()
    needed = 0
    for delta in range(32):
        distance = DISTANCE + delta
        origin = 31-delta
        seen = set()
        for i in range(distance % 2, WIDTH-21, 2):
            t = (distance+i)//2
            cone = phases[(t-START) % 16] >> i & ((1 << 22)-1)
            if native is not None:
                def observe(delay: int) -> int:
                    return native[t+delay-DISTANCE//2] >> origin
                if observe(0) & ((1 << 22)-1) != cone:
                    raise RuntimeError("mismatch near the left edge")
            v = cone & 3
            f = instruction(cone)
            g = instruction(five(cone))
            if native is not None:
                first = apply(f, v)
                second = apply(g, first)
                if (observe(5) & 3, observe(10) & 3) != (first, second):
                    raise RuntimeError("instruction execution mismatch")
            if (v, f, g) not in seen:
                seen.add((v, f, g))
                needed = max(needed, i+22)
        if len(seen) != 256:
            raise RuntimeError(f"missing cases at distance {distance}")
    return needed


def physical(seed: str, times: Iterable[int], width: int, backend: str) -> tuple[str, list[int]]:
    queries = "".join(f"{t} 0 {width}\n" for t in times)
    result = run([ROOT / "orbit_fast", backend], input=seed+"\n"+queries,
                 capture_output=True, check=True, text=True)
    name, *output = result.stdout.splitlines()
    return name, [int(bits[::-1], 2) for bits in output]


@cache
def orbit(n: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The first n carry rays and two script periods, from one live cell.

    Starting in the opposite bit order makes the rightmost change the
    least significant changed bit. The returned integers reverse this,
    with bit zero at two cells before the last carry ray.
    """
    if not 1 <= n <= 16:
        raise ValueError("this replay supports 1..16 commands")
    x = 1
    distances = []
    for t in range(1, (1 << (n-1))+1):
        x ^= x << 1 | x << 2
        if not t & (t-1):
            delta = x ^ 1
            distances.append((delta & -delta).bit_length()-1)
    left = distances[-1]+2
    taps = tuple(-d for d in distances)
    rows = [1 << left]
    for _ in range(2*(1 << n) + n):
        rows.append(five(rows[-1]))
    return taps, tuple(rows)


def selectors(n: int, origin: int, delays: Sequence[int]) -> int:
    rays, rows = orbit(n)
    return sum(shear(instruction(rows[origin+delays[u]] >> (j-rays[-1]))) << u
               for u, j in enumerate(rays))


def encode(word: Sequence[int], delays: Sequence[int] | None = None) -> int:
    """Return the first beat, on the single-bit orbit, for this flag script."""
    n = len(word)
    rays, rows = orbit(n)
    if delays is None:
        delays = range(n)
    if len(delays) != n or any(not 0 <= d <= n for d in delays):
        raise ValueError("the example stores delays up to the program length")
    m = 0
    for u, (j, bit) in enumerate(zip(rays, word)):
        if bit not in (0, 1):
            raise ValueError("expected binary selectors")
        if shear(instruction(rows[m+delays[u]] >> (j-rays[-1]))) != bit:
            m += 1 << u
    return m


def replay(n: int = 10, backend: str = "auto") -> str:
    """Native crossing and script replays. All observations are passive."""
    start = DISTANCE//2
    end = (DISTANCE+31+WIDTH-22)//2 + 10
    times = range(start, end+1)
    seed = "0"*(DISTANCE+31) + "1" + "0"*(WIDTH+64)
    name, samples = physical(seed, times, 53, backend)
    coverage(samples)
    rays, rows = orbit(n)
    width = 3-rays[-1]
    seed = "0"*(width-1) + "1" + "0"*(10*len(rows))
    _, output = physical(seed, range(0, 5*len(rows), 5), width, backend)
    if tuple(output) != rows:
        raise RuntimeError("native script orbit mismatch")
    return name


if __name__ == "__main__":
    n = 10
    print(f"All 256 cases in each diagonal class within {coverage()} cells")
    print(f"Ten carry rays: {orbit(n)[0]}")
    script = "0101110101"
    m = encode(list(map(int, script)))
    print(f"Script {script} starts at beat {m}, tick {5*m}")
    print(f"All replay comparisons match on {replay(n)}")
