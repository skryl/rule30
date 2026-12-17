"""Rule 30 selector gates and the cyclic tag compiler. See README.md.

The short octet selector is an independently searched finite fixture.
The sparse selector used for arbitrary lengths in Lean has much larger gaps.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.beacon import watch_head_beacon as beacon
from research.watch_head.emitter.watch_head_emitter import Book, place
from research.watch_head.rom import watch_head_rom as rom


def compile_bits(p: Program, mark: int, width: int | None = None) -> str:
    """Pack [designated entry, emit zeros, emit ones, idle] for each slot."""
    minimum = max(2, max(map(len, p.rules)))
    if width is None:
        width = minimum
    if width < minimum or not 0 <= mark < len(p.rules):
        raise ValueError("slot count or mark does not fit")
    return "".join(str(int(i == mark))+{"0": "100", "1": "010", "-": "000"}[b]
                   for i, rule in enumerate(p.rules) for b in rule.ljust(width, "-"))


def encode(word: str, size: int) -> str:
    return "".join(b*size for b in binary(word))


def unit(size: int) -> Book:
    return Book(Program(("",)*4), Program(("", "0"*size, "1"*size, "")), mask=0)


def tune(times: tuple[int, ...], bits: str) -> str:
    """Triangular tap programming on the project's saved sparse clocks."""
    if len(binary(bits)) != len(times) or any(t < 0 for t in times):
        raise ValueError("one nonnegative time per requested tap")
    z = ""
    for i, (t, b) in enumerate(zip(times, bits, strict=True)):
        c = beacon.clock(i+1)
        value = c.order[(c.phase[z+"0"]+t) % c.period][-1]
        z += str(int(value != b))
    return z


def writes(src: Row, gate: int, times: tuple[int, ...], backend: str = "auto"):
    windows = sorted((t+k, gate+t+k, 3 if not k else 1) for t in times for k in (0, 1))
    used, data = sample(src, windows, backend)
    table = {key[::2]: value for key, value in zip(windows, data, strict=True)}
    out = []
    for t in times:
        old, guard, pin = table[t, 3]
        new = table[t+1, 1]
        if guard != "0" or (pin == "0") != (old == new):
            raise AssertionError(("guard or update failed", t, old, guard, pin, new))
        out.append(old+pin+new)
    return used, out


def crossing(bits: str, backend: str = "auto"):
    """Three sparse writes to a single ray. The upper phase is unrestricted."""
    if len(binary(bits)) != 3:
        raise ValueError("supply exactly three bits")
    c = beacon.clock(5)
    taps = c.taps[::2]
    times = tuple((a-taps[0])//2+1 for a in taps)
    z = tune((times[0], 1, times[1], 1, times[2]), "0".join(bits))
    src = beacon.seed(unit(0), z)
    gate = src.start+taps[0]-4
    name, events = writes(src, gate, times, backend)
    if "".join(e[-1] for e in events) != bits:
        raise AssertionError(("unexpected program", z, bits, events))
    return name, events


@lru_cache(maxsize=1)
def octets() -> tuple[int, ...]:
    """Exhaust the 2**19 possible seeds in parallel, one bit plane per ray.

    Rays -1 and 0 start with 01 and toggle under the actual ROM. Keep all
    19 lower rays, including both neighbors of -20, for 512 ticks. Select
    the least returning seed for each octet with eight clear guards.
    """
    ones = (1 << (1 << 19))-1
    seed = [(ones // ((1 << (1 << k))+1)) << (1 << k) for k in range(19)] + [0, ones]
    x, keep, outputs = seed, ones, []
    for t in range(1, 513):
        x = [a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:])] + [x[-2] ^ ones, x[-1] ^ ones]
        if t < 240 and t % 30 == 1:
            keep &= ~x[1]
        if t < 240 and t % 30 == 2:
            outputs.append(x[0])
    for a, b in zip(x, seed, strict=True):
        keep &= ~(a ^ b)
    groups = [keep]
    for col in outputs:
        groups = [a & ~col for a in groups]+[a & col for a in groups]
    if len(groups) != 256 or not all(groups):
        raise AssertionError("incomplete eight-slot selector")
    return tuple((a & -a).bit_length()-1 for a in groups)


def dense_seed(bits: str, book: Book | None = None) -> Row:
    if len(binary(bits)) != 8:
        raise ValueError("expected an octet, earliest time first")
    upper = rom.base(book.deck("") if book else ())
    z = octets()[int(bits[::-1], 2)]
    return Row(rom.bits(z, 20)+upper.data, -20, "0", upper.right)


def dense(bits: str, backend: str = "auto"):
    """Ordinary Rule 30 replay of the short selector under the real socket."""
    row = dense_seed(bits)
    times = tuple(1+30*i+512*k for k in range(2) for i in range(8))
    used, events = writes(row, -20, times, backend)
    _, (final,) = sample(row, [(512, 492, 21)], backend)
    if final != cone(row, -20, 1) or "".join(e[-1] for e in events) != bits*2:
        raise AssertionError(("unexpected return", bits, events, final))
    return used, events


def adjust(n: int, h: int, offsets: tuple[int, ...], fresh: str, suffix: str) -> int:
    """Stream delay bits, using just the finite calendar and the width."""
    a = n % (1 << h)
    b = offsets[(offsets.index(a)+1) % len(offsets)]
    output = beacon.rewrite(f"{n-a:b}"[::-1], fresh, suffix)
    r = output.index("1", h)
    low = rom.bits((b-a) % (1 << h), h)
    mid = "1"*(r-h)+"0" if a > b else "0"*(r-h)+"1"
    return int((low+mid+output[r+1:])[::-1], 2)


@dataclass(frozen=True)
class Command:
    head: str
    mark: bool
    data: str
    delay: int


def observe(x: Row, selector: bool, n: int, h: int, offsets: tuple[int, ...]) -> Command:
    """No input, source program, logical address or step number in the reader."""
    def read(i):
        return rom.decision(x, place(selector, i))

    stop, zero, one = (x[i] for i in (12, 14, 202))
    if stop+zero+one != 1:
        raise ValueError("bad upper phase")
    if stop:
        return Command("", False, "", 0)
    fresh = suffix = data = ""
    for i in range(5*(len(offsets)+2)+1):
        if not read(1+5*i):
            delay = adjust(n, h, offsets, fresh, suffix)
            return Command(str(one), selector and read(0), data, delay)
        fresh += str(int(read(2+5*i)))
        suffix += str(int(read(3+5*i)))
        if read(4+5*i):
            data += str(int(read(5+5*i)))
    raise ValueError("unterminated instruction")


@lru_cache(maxsize=64)
def upper(size: int, residue: int) -> Row:
    return rom.panel(unit(size).deck(""), residue)


def compare(p: Program, mark: int, word: str, steps: int) -> list[Command]:
    """Cross-check the compiler, upper ROM, timing rule and a short calendar.

    The eight-slot selector uses actual returning gates. For larger programs
    the selector is supplied as a test vector. Padding and cadence are small
    arithmetic fixtures in both cases. No enormous lower patch is built.
    """
    track = compile_bits(p, mark)
    size = len(track)//len(p.rules)
    offsets = tuple(30*i for i in range(len(track)))
    h = max(8, offsets[-1].bit_length())
    exponent = 9
    while exponent <= h:
        exponent += 4
    q, pad = 1 << exponent, 1 << h
    if len(track) == 8:
        _, events = dense(track)
        selector = "".join(e[-1] for e in events[:8])
    else:
        selector = track
    j, w, result = 0, encode(word, size), []
    for phase, tape in p.states(word, steps):
        if w != encode(tape, size) or phase != j//size % len(p.rules):
            raise AssertionError(("source mismatch", j, w, tape))
        for _ in range(size):
            a = j % len(offsets)
            s = rom.launch(j, w)
            n = pad+q*s+offsets[a]
            cmd = observe(upper(size, s % 15), selector[a] == "1", n, h, offsets)
            result.append(cmd)
            marked = phase == mark and tape.startswith("1") and j % 4 == 0
            if cmd.head != w[:1] or cmd.mark != marked:
                raise AssertionError(("bad decision", j, w, cmd))
            if not w:
                return result
            j, w = j+1, w[1:]+cmd.data
            if n+cmd.delay != pad+q*rom.launch(j, w)+offsets[j % len(offsets)]:
                raise AssertionError(("bad duration", j, cmd))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", default="10010110")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, replay = dense(args.bits, args.backend)
    print(f"{name} replay, ray -20, result at second tick")
    for k, event in enumerate(replay):
        print(f"tick {1+30*(k%8)+512*(k//8):3d}  {event[0]} XOR {event[1]} -> {event[2]}")
