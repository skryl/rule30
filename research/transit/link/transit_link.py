"""Physical controlled toggles and a scan on the sparse carry rays.

For the Python model, bit j is ray -j, relative to the rightmost live cell.
The native runner uses the opposite convention and evolves ordinary cones.
"""

from collections.abc import Sequence
from dataclasses import dataclass

from research.transit.west.transit_west import check


@dataclass(frozen=True)
class Gate:
    period: int
    delay: int
    bias: int
    signs: tuple[int, int, int]

    def route(self, q: int) -> int:
        """First higher launch after the fixed minimum of 3 or 4 periods."""
        return (q + 5 - self.bias) // 2

    def prior(self, d: int, k: int) -> int:
        return 2*k - (5-2*self.bias if d else 4)


@dataclass(frozen=True)
class Orbit:
    seed: int
    rays: tuple[int, ...]
    rows: tuple[int, ...]

    def bit(self, t: int, i: int) -> int:
        return self.rows[t] >> self.rays[i] & 1

    def read(self, t: int, i: int, count: int) -> int:
        return sum(self.bit(t, i+j) << j for j in range(count))

    def gate(self, i: int) -> Gate:
        j, k = self.rays[i:i+2]
        if j < self.seed.bit_length()+1:
            raise ValueError("the source and its right neighbor must start blank")
        p = 1 << i
        delay = next(d for d in range(1, (k-j+1)//2+1)
                     if self.rows[p] >> (k-2*d) & 3)
        bias = self.bit(p, i+1)
        table = [(self.bit(p*q, i), self.bit(p*q, i+1),
                  self.bit(p*q, i+2) ^ self.bit(p*(q+1), i+2)) for q in range(4)]
        z = int(sum(t[2] for t in table) > 2)
        [(u, v)] = [(a, b) for a, b, f in table if f != z]
        return Gate(p, delay, bias, (1-u, 1-v, z))

    def verify(self, i: int, count: int) -> set[int]:
        """Check pulses, write times, nonlinear feedback and transfer times."""
        g = self.gate(i)
        p, delay, bias = g.period, g.delay, g.bias
        l, m, z = g.signs
        k = self.rays[i+1]
        if delay > p:
            raise ValueError("pulse missed its slot")
        checkpoints = set()
        for q in range(count):
            t = p*q
            a, b, c = (self.bit(t, i+j) for j in range(3))
            path = self.rows[t] >> (k-2*delay) & ((1 << (2*delay))-1)
            if a != q % 2 or path > 3 or bool(path) != a:
                raise ValueError("incorrect cleared gap or pulse")
            out = a ^ b
            nxt = 2*p*g.route(q)
            if not (nxt-2*p < t+(4-bias)*p <= nxt):
                raise ValueError("incorrect launch time")
            for v in range(delay):
                if self.bit(t+v, i+1) != b or self.bit(t+p+v, i+1) != out ^ bias:
                    raise ValueError("hold failure")
                checkpoints.update((t+v, t+p+v))
            if self.bit(t+delay, i+1) != out or self.bit(nxt, i+1) != out:
                raise ValueError("controlled toggle or handoff failure")
            if self.bit(t+p, i+2) != c ^ z ^ ((a ^ l) & (b ^ m)):
                raise ValueError("nonlinear update failure")
            if a == l and self.bit(t+2*p, i+2) != c ^ out ^ bias ^ m:
                raise ValueError("consumption failure")
            checkpoints.update((t+delay, nxt, t+2*p))
        return checkpoints

    def schedule(self, i: int, d: int, word: Sequence[int], end: int = 6) -> list[int]:
        """Return physical launch times with specified control and scan data."""
        if min([d, *word]) < 0 or max([d, *word]) > 1 or end < 5:
            raise ValueError("expected bits and final launch number at least 5")
        controls = [d]
        for b in word:
            controls.append(controls[-1] ^ b)
        q = end + ((end ^ controls[-1]) & 1)
        times = [q << (i+len(word))]
        for off in reversed(range(len(word))):
            g = self.gate(i+off)
            q = g.prior(controls[off], q)
            times.append(q*g.period)
        times.reverse()
        for j, (lo, hi, b) in enumerate(zip(times[:-1], times[1:], word, strict=True)):
            g = self.gate(i+j)
            if (2*g.period*g.route(lo//g.period) != hi or
                    self.read(lo, i+j, 2) != controls[j] + 2*b or
                    self.bit(lo+g.delay, i+j+1) != controls[j+1] or
                    self.bit(hi, i+j+1) != controls[j+1]):
                raise ValueError("wrong gate, datum or outgoing control")
        return times

    def replay(self, times: set[int], backend: str = "auto") -> str:
        width = self.rays[-1]+1
        seed = format(self.seed, f"0{width}b") + "0"*(2*max(times))
        queries = [(t, 0, width, int(format(self.rows[t], f"0{width}b")[::-1], 2))
                   for t in times]
        return check(seed, queries, backend)


def orbit(seed: int, n: int) -> Orbit:
    """First n+3 rays. Only the strip down to the last ray is retained."""
    if n < 1 or n > 17 or seed <= 0 or not seed & 1:
        raise ValueError("use 1..17 levels and a positive seed with rightmost bit high")
    width = seed.bit_length()+4*n+8
    while True:
        mask = (1 << width)-1
        x, rays = seed, []
        for t in range(1, (1 << (n+2))+1):
            x = (x ^ (x << 1 | x << 2)) & mask
            if not t & (t-1):
                diff = x ^ seed
                if not diff:
                    break
                rays.append((diff & -diff).bit_length()-1)
        else:
            break
        width *= 2
    mask = (1 << (rays[-1]+1))-1
    rows = [seed]
    for _ in range(16 << n):
        x = rows[-1]
        rows.append((x ^ (x << 1 | x << 2)) & mask)
    return Orbit(seed, tuple(rays), tuple(rows))


def demo(backend: str = "auto") -> None:
    o = orbit(15, 12)
    i = 4
    word = [1, 0, 1, 1, 0, 0, 1, 0]
    times = o.schedule(i, 1, word)
    samples = set(times)
    for j, t in enumerate(times[:-1], i):
        g = o.gate(j)
        samples.update(o.verify(j, 8))
        samples.add(t+g.delay)
        u = o.bit(t, j)
        v = o.bit(t, j+1)
        print(f"t={t:5}  rays {-o.rays[j]:3} → {-o.rays[j+1]:3}  "
              f"{u} XOR {v} = {u^v} at t={t+g.delay}")
    name = o.replay(samples, backend)
    print(f"{name} matched {len(samples)} whole-strip checks through tick {max(samples)}.")


if __name__ == "__main__":
    demo()
