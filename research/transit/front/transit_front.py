"""Eight-tick crossings and simultaneous raw data at Rule 30 carry rays."""

from research import REPO_ROOT
from collections.abc import Iterator
from pathlib import Path
from subprocess import run

ROOT = REPO_ROOT


def crossing(prefix: int) -> dict[int, list[int]]:
    """First bit 1 at position 0, then 13 arbitrary bits, low bit first.

    Record the pairs j,j+1 with j=-d, at offsets -3..12 from the moving
    left edge. The range has eight samples per d. The low bit is ray j.
    """
    if not 0 <= prefix < 1 << 13:
        raise ValueError("expected a 13-bit prefix")
    result = {15: [], 16: []}
    x = (prefix << 1) | 1
    for t in range(15):
        for d, pairs in result.items():
            i = 2*t - d
            if -3 <= i <= 12:
                pairs.append((x << 3) >> (i+3) & 3)
        x = (x << 2) ^ (x | x << 1)
    return result


def registers() -> tuple[list[int], dict[tuple[int, int], int], list[int]]:
    """One live bit. Enumerate all 4 control pairs × 16 stored words.

    Bit d is ray -d, so these row integers read in the opposite direction
    to the front prefixes. Truncation is exact in this moving frame.
    """
    mask = (1 << 32) - 1
    rows = [1]
    for _ in range(4112):
        x = rows[-1]
        rows.append((x ^ (x << 1 | x << 2)) & mask)
    rays = []
    for i in range(7, 11):
        delta = rows[1 << i] ^ rows[0]
        rays.append(-((delta & -delta).bit_length()-1))
    j = rays[0]

    def bit(t: int, ray: int) -> int:
        return rows[t] >> -ray & 1

    def record(t: int) -> tuple[int, int]:
        pair = bit(t, j+1) | (bit(t, j+2) << 1)
        word = sum(bit(t, r) << k for k, r in enumerate(rays))
        return pair, word

    hits = {}
    for pair in range(4):
        start = next(t for t in range(16) if -3 <= j+1+2*t <= 12 and record(t)[0] == pair)
        for word in range(16):
            t = start
            for k, r in enumerate(rays):
                if bit(t, r) != (word >> k & 1):
                    t += 1 << (7+k)
            for s in (t, t+2048):
                if record(s) != (pair, word) or bit(s+1, j) != ((word & 1) ^ bool(pair)):
                    raise AssertionError("register or gate mismatch")
            hits[pair, word] = t
    return rays, hits, rows


def crossing_samples() -> Iterator[tuple[int, int, str]]:
    windows = [crossing(x) for x in range(8192)]
    for d in (15, 16):
        for k in range(8):
            t = (d-2)//2 + k
            for lane, window in enumerate(windows):
                yield t, 32*lane+16-d, f"{window[d][k]:02b}"[::-1]


def replay(backend: str = "auto") -> str:
    """Check both windows for all prefixes and 4,113 rows on one seed."""
    def verify(seed: str, samples: Iterator[tuple[int, int, str]]) -> str:
        queries, expected = [], []
        for t, pos, bits in samples:
            queries.append(f"{t} {pos} {len(bits)}\n")
            expected.append(bits)
        result = run([ROOT / "orbit_fast", backend], input=seed+"\n"+"".join(queries),
                     capture_output=True, check=True, text=True)
        name, *output = result.stdout.splitlines()
        if output != expected:
            raise RuntimeError("native Rule 30 crossing mismatch")
        return name

    seed = "".join("0"*16 + "1" + f"{v:013b}"[::-1] + "00" for v in range(8192))
    verify(seed, iter(sorted(crossing_samples())))
    _, _, rows = registers()
    return verify(f"{1:032b}" + "0"*(2*len(rows)),
                  ((t, 0, f"{x:032b}") for t, x in enumerate(rows)))


if __name__ == "__main__":
    for i in range(8192):
        if any(set(w) != set(range(4)) for w in crossing(i).values()):
            raise AssertionError(i)
    addresses, times, _ = registers()
    print(f"All {len(times)} cases at {addresses}, last first-block sample at tick {max(times.values())}")
    print(f"All comparisons match on {replay()}")
