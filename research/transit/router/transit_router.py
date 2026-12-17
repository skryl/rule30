"""Synthesize and replay a stack of recurring pulse selectors."""

import argparse
from dataclasses import dataclass
from functools import cache
from itertools import product
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT


def tick(x: int) -> int:
    """Bit j is the cell on physical ray -j."""
    return x ^ (x << 1 | x << 2)


def bit(x: int, j: int) -> int:
    return x >> j & 1


def advance(x: int, ticks: int, width: int) -> int:
    mask = (1 << width)-1
    x &= mask
    for _ in range(ticks):
        x = tick(x) & mask
    return x


@dataclass(frozen=True)
class Base:
    word: int
    period: int

    @property
    def site(self) -> int:
        return self.word.bit_length()-1

    @cache
    def tap(self, i: int) -> int:
        width = self.word.bit_length()+32
        while True:
            z = advance(self.word, self.period << i, width) ^ self.word
            if z:
                return (z & -z).bit_length()-1
            width *= 2


ROOT_BASE = Base(1, 2)


@dataclass(frozen=True)
class Gate:
    base: Base
    j: int
    p: int
    phase: int
    contact: int
    delay: int
    polarity: int
    delta: int
    bias: int

    @property
    def q(self) -> int:
        return self.j+1

    @cache
    def stage(self, b: int) -> int:
        d = bit(advance(self.base.word, self.phase, self.q), self.j)
        return self.phase + self.p*(d == b)

    @cache
    def child(self, b: int) -> Base:
        word = advance(self.base.word, self.stage(b)+1, self.q) | (1 << self.q)
        return Base(word, 2*self.p)

    def tag(self, x: int) -> int:
        """Program bit at the crossing, before the literal reload."""
        return bit(x, self.q) ^ (self.delta & bit(x, self.j)) ^ self.bias

    @cache
    def table(self) -> dict[int, tuple[int, int]]:
        out = {}
        mask = (1 << (self.q+1))-1
        for b in range(2):
            x = self.child(b).word
            for t in range(2*self.p):
                if x in out:
                    raise RuntimeError("nonunique program or clock")
                out[x] = b, t
                x = tick(x) & mask
            if x != self.child(b).word:
                raise RuntimeError("missing source return")
        return out

    def read(self, x: int) -> tuple[int, int]:
        return self.table()[x & ((1 << (self.q+1))-1)]


@cache
def synthesize(base: Base) -> Gate:
    level = int(base.tap(1) == base.tap(0)+1)
    j, p = base.tap(level), base.period << level
    if base.tap(level+1) <= j+1:
        raise RuntimeError("three consecutive taps")
    rows = [base.word]
    mask = (1 << (j+2))-1
    for _ in range(2*p):
        rows.append(tick(rows[-1]) & mask)
    if rows[0] != rows[-1]:
        raise RuntimeError("gap did not return")

    def delta(t: int) -> int:
        return bit(rows[t] ^ rows[(t+p) % (2*p)], j+1)

    r = max(t for t in range(2*p) if not delta(t) and not bit(rows[t], j-1))
    c = (j-base.site+1)//2
    w = c+(r-c) % p
    pol = bit(rows[c] ^ rows[w], j)
    bias = bit(rows[c] ^ rows[w], j+1) ^ (bit(rows[c], j) & delta(c))
    return Gate(base, j, p, r, c, w, pol, delta(c), bias)


def code(program: str, b: int) -> str:
    if set(program)-set("01") or b not in (0, 1):
        raise ValueError("binary program and final selector required")
    return "".join("1"+v for v in program)+"0"+str(b)


@cache
def stack(program: str, b: int) -> tuple[Gate, ...]:
    gates = []
    base = ROOT_BASE
    for v in code(program, b):
        g = synthesize(base)
        gates.append(g)
        base = g.child(int(v))
    return tuple(gates)


def parse(x: int, width: int) -> tuple[str, int, Gate, int]:
    """Read the entire program and terminal phase, without its length."""
    base = ROOT_BASE
    data = ""
    payload = False
    while True:
        g = synthesize(base)
        if g.q >= width:
            raise ValueError("window ends inside the program")
        b, t = g.read(x)
        if payload:
            data += str(b)
            payload = False
        elif not b:
            last = synthesize(g.child(0))
            if last.q >= width:
                raise ValueError("missing terminal site")
            b, t = last.read(x)
            return data, b, last, t
        else:
            payload = True
        base = g.child(b)


def encode(program: str, b: int, d: int, h: int, width: int) -> int:
    if d not in (0, 1) or h < 0:
        raise ValueError("expected one input bit and a nonnegative register")
    g = stack(program, b)[-1]
    return advance(g.child(b).word, g.p*(2*h+(d ^ b)+1)-1, width)


def recover(x: int, width: int, precision: int) -> tuple[str, int, int, int]:
    """Read the terminal input at a gate, with H modulo 2^precision."""
    program, b, g, t = parse(x, width)
    if (t+1) % g.p:
        raise ValueError("outside a terminal gate")
    d = bit(x, g.j)
    y = advance(x, 1 if d ^ b else g.p+1, width)
    base = g.child(b)
    phase = 0
    for k in range(precision):
        j = base.tap(k)
        if j >= width:
            raise ValueError("window ends inside memory")
        z = advance(base.word, base.period*phase, j+1)
        phase |= bit(y ^ z, j) << k
    return program, b, d, (phase-1) % (1 << precision)


def sample(x: int, width: int, stop: int, backend: str) -> list[int]:
    """Collect every tick of a right-moving window on the same orbit."""
    if backend == "python":
        rows = [x]
        mask = (1 << width)-1
        for _ in range(stop):
            rows.append(tick(rows[-1]) & mask)
        return rows
    data = f"{x:0{width}b}" + "0"*(2*stop) + "\n"
    requests = "".join(f"{t} 0 {width}\n" for t in range(stop+1))
    out = run([ROOT / "orbit_fast", backend], input=data+requests,
              text=True, capture_output=True, check=True)
    rows = [int(line, 2) for line in out.stdout.splitlines()[1:]]
    if len(rows) != stop+1:
        raise RuntimeError("short native trace")
    return rows


def probe(rows: list[int], t: int, source: int, j: int) -> int:
    k = j-source
    return bit(rows[t+k//2], j) ^ (1-(k & 1))


def transfer(rows: list[int], t: int, g: Gate, b: int) -> bool:
    """Test a pulse beginning at t on the source immediately above g."""
    j = g.base.site
    c, w = t+g.contact, t+g.delay
    hit = not any(probe(rows, t, j, k) for k in range(j+1, g.j))
    age = g.read(rows[t])[1]
    if hit != ((g.stage(b)+1+age) % g.p == 0):
        raise RuntimeError("wrong pulse selected")
    if not hit:
        return False
    old = probe(rows, t, j, g.j)
    crossed = bit(rows[c], g.j)
    if old != bit(rows[t], g.j) or crossed == old:
        raise RuntimeError("crossing failed")
    if g.tag(rows[c]) != b:
        raise RuntimeError("invalid transported program bit")
    if bit(rows[w], g.j) != crossed ^ g.polarity or bit(rows[w], g.q) != b:
        raise RuntimeError("missed input or program reload")
    if bit(rows[w+1], g.q) != crossed ^ g.polarity ^ b:
        raise RuntimeError("wrong downstream pulse")
    return True


def memory(rows: list[int], t: int, base: Base, h: int) -> int:
    k = ((h+1) & -(h+1)).bit_length()-1
    stop = base.tap(k)
    for j in range(base.site+1, stop+1):
        if probe(rows, t, base.site, j) != int(j == stop):
            raise RuntimeError("wrong first hit")
    for i in range(k+1):
        j = base.tap(i)
        if bit(rows[t+(j-base.site+1)//2], j) != 1-bit(h+1, i):
            raise RuntimeError("wrong memory write")
    return stop


@dataclass(frozen=True)
class Report:
    gate_count: int
    period: int
    input_site: int
    source: int
    connections: tuple[int, ...]
    stops: tuple[int, ...]
    latency: int
    chains: int


def verify(program: str, b: int, d: int, h: int, steps: int = 4,
           backend: str = "auto") -> Report:
    if steps < 1:
        raise ValueError("a positive step count is required")
    gs = stack(program, b)
    bits = [int(v) for v in code(program, b)]
    g = gs[-1]
    base = g.child(b)
    precision = (h+steps+1).bit_length()
    width = base.tap(precision)+2
    start = encode(program, b, d, h, width)
    end = g.p*steps
    rows = sample(start, width, end+width+g.p+1, backend)
    counts = [0]*(len(gs)-1)
    stops = []
    latency = sum(z.delay+1 for z in gs[1:])
    if latency >= 4*g.p:
        raise RuntimeError("delay exceeds four terminal periods")
    chains = 0
    for t, x in enumerate(rows[:end]):
        text, tag, last, phase = parse(x, width)
        if (text, tag, last) != (program, b, g) or ((phase+1) % g.p == 0) != (t % g.p == 0):
            raise RuntimeError("incorrect program or gate marker")
        if t % g.p == 0:
            if t >= latency:
                chain(rows, t-latency, gs, bits)
                chains += 1
            if recover(x, width, precision) != (program, b, d, h):
                raise RuntimeError("terminal state mismatch")
            if ((phase+1) % (2*g.p) == 0) != bool(d ^ b):
                raise RuntimeError("incorrect launch marker")
            if d ^ b:
                stops.append(-memory(rows, t+1, base, h))
                h += 1
            d ^= 1
            if rows[t+g.p] != encode(program, b, d, h, width):
                raise RuntimeError("phase invariant failed")
        for k, (z, u) in enumerate(zip(gs, bits, strict=True)):
            tag, age = z.read(x)
            if tag != u:
                raise RuntimeError("wrong program bit")
            if (age+1) % z.p:
                continue
            a = bit(x, z.j)
            live = bit(rows[t+1], z.q)
            if bit(x, z.j-1) or bit(x, z.q) != u or live != (a ^ u):
                raise RuntimeError("wrong literal gate")
            if bit(rows[t+z.p], z.q) != u or bit(rows[t+z.p], z.j) == a:
                raise RuntimeError("bad restoration")
            if live and k+1 < len(gs):
                counts[k] += transfer(rows, t+1, gs[k+1], bits[k+1])
    if any(n != end//z.p for n, z in zip(counts, gs[1:], strict=True)):
        raise RuntimeError("incorrect link frequency")
    return Report(len(gs), g.p, -g.j, -g.q, tuple(counts), tuple(stops), latency, chains)


def chain(rows: list[int], t: int, gs: tuple[Gate, ...], bits: list[int]) -> tuple[int, ...]:
    """Follow the same pulse path all the way to one terminal gate."""
    dates = []
    for k, (g, b) in enumerate(zip(gs, bits, strict=True)):
        if k:
            if not transfer(rows, t+1, g, b):
                raise RuntimeError("missing link in chain")
            t += 1+g.delay
        if (g.read(rows[t])[1]+1) % g.p or bit(rows[t], g.q) != b:
            raise RuntimeError("missed a gate in the chain")
        if k+1 < len(gs) and not bit(rows[t+1], g.q):
            raise RuntimeError("premature suppression")
        dates.append(t)
    return tuple(dates)


def diagnostic(g: Gate, backend: str = "auto") -> None:
    """Separate installations of both crossed bits and both program bits."""
    width = g.q+8
    upper = advance(g.base.word, g.contact, g.j)
    for q, d in product(range(2), repeat=2):
        x = upper | (d << g.j) | (q << g.q) | (0b10101 << (g.q+1))
        b = g.tag(x)
        rows = sample(x, width, 4*g.p+1, backend)
        for k in range(4):
            c = k*g.p
            w = c+g.delay-g.contact
            if g.tag(rows[c]) != b or bit(rows[c], g.j) != d ^ (k & 1):
                raise RuntimeError("modified program or crossing")
            if bit(rows[w+1], g.q) != b ^ d ^ g.polarity ^ (k & 1):
                raise RuntimeError("changed input did not follow the affine law")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--program", default="01")
    parser.add_argument("--selector", type=int, default=1)
    parser.add_argument("--input", type=int, default=0)
    parser.add_argument("--high", type=int, default=5)
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    if args.all:
        for size in range(4):
            for word in product("01", repeat=size):
                for b, d in product(range(2), repeat=2):
                    verify("".join(word), b, d, 3, 4, args.backend)
        print("All 60 short programs and terminal input pairs passed")
    for g in stack(args.program, args.selector):
        diagnostic(g, args.backend)
    print(verify(args.program, args.selector, args.input, args.high, args.steps, args.backend))
