"""A three-register write inside the unbounded ordered controller.

A phase packet takes D=8N+1 ticks, with N=2^(k+1). The first three
payload cells A,X,Y follow exactly the ordinary one-tick rule on each
launch. Deeper data receives the full, unshortened packet of D trits.

The caller and carry modes use distinct cuts of the same seed. Each
sample uses one unmodified orbit, including each operand comparison.
"""

from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_cycle import (
    Cycle, _row, _window, discover, feed, sample, witness)


class Port(Cycle):
    @property
    def duration(self):
        return 8*self.size+1

    def code(self, i):
        start = i % self.size
        return (self.trits*9)[start:start+self.duration]

    def choice(self, i):
        return int(self.trits[i % self.size] != "0")

    def caller(self, i):
        return self.header(i) >> self.ray


def packets(seed, k, *, carry=False, backend="auto"):
    """Select the caller itself, or the cell before the higher digit."""
    c = discover(seed, k+int(carry), backend=backend)
    if carry:
        r = c.ray-1
        n = c.size//2
        phases = tuple(x & ((1 << (r+1))-1) for x in c.phases[:n])
        trits = "".join("2" if x >> r else str(((x << 1) >> r) & 1)
                        for x in phases)
        result = Port(seed, r, phases, trits)
        if sum(t != "0" for t in trits) % 2 != 1:
            raise AssertionError("carry not complemented after a lap")
    else:
        result = Port(seed, c.ray, c.phases, c.trits)
    if len({result.code(i) for i in range(result.size)}) != result.size:
        raise AssertionError("two packets have the same trit sequence")
    return result


def _step(d, g, b):
    a, x, y = d & 1, d >> 1 & 1, d >> 2 & 1
    return a ^ g | (x ^ (a | b)) << 1 | (y ^ (x | a)) << 2


def trace(port, phase, payload, *, commands=None, width=24, backend="auto"):
    """Compare direct and paced low cells, the full payload and every write."""
    if commands is None:
        commands = port.size+2
    if commands < 1 or width < 3 or not 0 <= payload < (1 << width):
        raise ValueError("need positive duration and a payload fitting at least three cells")
    d, r = port.duration, port.ray
    times = sorted(set(range(commands+1)) | {d*i for i in range(commands+1)})
    row = port.install(phase, payload)
    engine, images = sample(row, [_window(t, r+1+width) for t in times], backend)
    rows = {t: int(v, 2) for t, v in zip(times, images)}
    low = []
    for j in range(commands+1):
        if (rows[j] ^ rows[d*j]) % (1 << (r+4)):
            raise AssertionError("paced low cells differ from ordinary ticks")
        data, header = divmod(rows[d*j], 1 << (r+1))
        if (data, header) != (payload, port.header(phase+j)):
            raise AssertionError(("wrong full packet", phase, j))
        low.append(data & 7)
        if j and low[-1] != _step(low[-2], port.choice(phase+j-1), port.caller(phase+j-1)):
            raise AssertionError("wrong three-cell command")
        if j >= 2:
            a, x, y = low[-3] & 1, low[-3] >> 1 & 1, low[-3] >> 2
            if low[-1] >> 2 != y ^ ((a == x) & (a ^ (low[-2] & 1))):
                raise AssertionError("generated transition failed to write the operand")
        if j < commands:
            payload = feed(data, port.code(phase+j)) % (1 << width)
    return engine, tuple(low)


def gate(port, *, extra=173, backend="auto"):
    """Y at command three is NOT Y XOR (A AND literal caller bit)."""
    if port.size < 4:
        raise ValueError("caller needs level at least one")
    i = next(t for t in range(port.size//2) if port.caller(t) == port.caller(t+1))
    j = i+port.size//2
    if port.header(i) ^ port.header(j) != 1 << port.ray:
        raise AssertionError("phase edit was not a literal single cell")
    for phase in (i, j):
        c = port.caller(phase)
        for a in (0, 1):
            for y in (0, 1):
                data = a | 2 | (y << 2) | (extra << 3)
                _, v = trace(port, phase, data, commands=3, backend=backend)
                expected = a ^ c | (1-(a | c)) << 1 | (1-y) << 2
                if v[1] != expected or v[3] >> 2 != (1-y) ^ (a & c):
                    raise AssertionError("incorrect product gate")
    return i, j


def transfer(port, *, extra=173, backend="auto"):
    """A complete lap flips A, then A controls a write with arbitrary X,Y."""
    n = port.size
    i = next(t for t in range(n) if port.choice(t))
    delivered = {}
    for d in range(8):
        _, v = trace(port, i, d | (extra << 3), backend=backend)
        if (v[n] ^ d) & 1 != 1:
            raise AssertionError("higher digit did not flip")
        a, x, y = v[n] & 1, v[n] >> 1 & 1, v[n] >> 2
        if v[n+2] >> 2 != y ^ (a == x):
            raise AssertionError("higher digit did not control the next write")
        delivered[v[n]] = d
    if len(delivered) != 8:
        raise AssertionError("delivery is not a permutation of raw operands")
    return i, tuple(delivered[j] for j in range(8))


def levels(seed, k, width, *, backend="auto"):
    """Read successive high digits on the original N+1 command schedule."""
    if width < 1:
        raise ValueError("need at least one higher register")
    n = 2 << k
    stations = [discover(seed, k+j+1, backend=backend).ray for j in range(width)]
    length = (n << width)+1
    _, images = sample(_row(seed), [_window((n+1)*j, stations[-1]+1)
                                    for j in range(length)], backend)
    words = [sum((int(image, 2) >> station & 1) << j
                 for j, station in enumerate(stations)) for image in images]
    if words[0] != words[-1]:
        raise AssertionError("highest digit failed to return")
    maps = []
    for i in range(n):
        p = dict(zip(words[i:-1:n], words[i+1::n]))
        if len(p) != 1 << width or len(set(p.values())) != 1 << width:
            raise AssertionError("phase failed to permute higher digits")
        maps.append(tuple(p[j] for j in range(1 << width)))
    flip = [p[0] & 1 for p in maps]
    if any((x ^ y) & 1 != flip[i] for i, p in enumerate(maps) for x, y in enumerate(p)):
        raise AssertionError("first digit request depends on the higher word")
    if sum(flip) % 2 != 1 or all(a == b for a, b in zip(flip, flip[n//2:])):
        raise AssertionError("missing opposite phase selection")
    return tuple(stations), tuple(maps)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=185)
    parser.add_argument("--level", type=int, default=3)
    parser.add_argument("--digits", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    kw = {"backend": args.backend}
    stations, maps = levels(args.seed, args.level, args.digits, **kw)
    print("higher stations", stations, "permutations", len(maps))
    for carry in (False, True):
        p = packets(args.seed, args.level, carry=carry, **kw)
        engine, _ = trace(p, 0, args.seed >> (p.ray+1), **kw)
        print(engine, "cut", p.ray, "packets", p.size, "duration", p.duration)
        if carry:
            print("carry phase and delivery inverse", transfer(p, **kw))
        else:
            print("literal gate phases", gate(p, **kw))
        if args.all:
            for i in range(p.size):
                for d in range(8):
                    trace(p, i, d | (173 << 3), **kw)
                for j in range(i):
                    witness(p, i, j, **kw)
            print(8*p.size, "starts", p.size*(p.size-1)//2, "finite witnesses")
