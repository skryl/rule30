"""Generate raw Rule 30 rows for the weighted pulse, ordered queue and two-pop register."""

from argparse import ArgumentParser
from functools import cache
from pathlib import Path

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_nand import layers as nand
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, layers, pair, tick
from research.hidden_tile.follow.hidden_tile_follow_unary import fields


def _check(code):
    if any(not isinstance(k, int) or k < 0 or b not in (0, 1) for k, b in code):
        raise ValueError("supply nonnegative integer weights and Boolean data")


def padding(code):
    _check(code)
    return 5*(22 + 61*len(code) + 4050*sum(k for k, _ in code)) % 34


def width(code):
    """Number of sites in the weighted bank, including neutral padding, before launch."""
    return 8649*(len(code)+padding(code)) + 555930*sum(k for k, _ in code)


def age(code):
    return 1876 + 6467*(len(code)+padding(code)) + 415170*sum(k for k, _ in code)


def delay(code):
    _check(code)
    return sum(k for k, b in code if not b)


def arrival(code):
    return age(code) + 3060*delay(code)


@cache
def _invert(p):
    """Two samples followed by an inverting panel, consumed east to west."""
    return ((layers(1)[p] << (1194+3789)) |
            (layers(1)[(p+13) % 34] << 3789) |
            fields("N")[(p+26) % 34])


def chunks(code):
    """Yield (width, packed word) east to west. Bit 0 is west in every word."""
    tail = [(0, False)] * padding(code)
    yield CODE["high"]
    yield 2472, nand(0)[30]
    p = 46
    for k, b in [*code, *tail]:
        yield 2472, nand(b)[p % 34]
        yield 1194, layers(1)[(p+16) % 34]
        p += 29
        for _ in range(90*k):
            yield 6177, _invert(p % 34)
            p += 45
        yield 1194, layers(1)[p % 34]
        yield 3789, fields("1")[(p+13) % 34]
        p += 32
    assert p % 34 == 24


def signal(code):
    """Packed Delay.signal from site 0 through width(code)+2520 on zero background."""
    return pack(chunks(code))


def pack(sections):
    """Combine sections in signal order without repacking the accumulated row."""
    data = bytearray()
    carry = bits = 0
    for n, word in sections:
        value = (carry << n) | word
        whole, bits = divmod(bits+n, 8)
        data.extend((value >> bits).to_bytes(whole, "big"))
        carry = value & ((1 << bits)-1)
    return (int.from_bytes(data, "big") << bits) | carry


def dial(t):
    """Twelve cells at age t of the 1088-tick orbit with phase-18 initial boundary."""
    value = 3748
    for r in range(t % 1088):
        value = tick(value | (pair(18+r) << 12)) & 4095
    return value


def board(code):
    """Packed initial row, bit 0 at site -12. The pulse and the dial share seam 0."""
    return (signal(code) << 12) | dial(-age(code))


def initial(code):
    return Row(f"{board(code):0{12+width(code)+2521}b}"[::-1], -12)


def packet(a):
    return a + "1" if a and "1" not in a else a


def ordered(rules, word, phase=0, scale=1):
    """Order.plan. Words and appendants are binary strings, queue head first."""
    if not rules or not 0 <= phase < len(rules) or scale < 1:
        raise ValueError("provide a program, a valid phase and a positive scale")
    for a in rules:
        binary(a)
    code = []
    for j, bit in enumerate(binary(word)):
        a = packet(rules[(phase+j) % len(rules)])
        code.append((scale * int(a[::-1] or "0", 2), bit == "0"))
        scale <<= len(a)
    return code


def decode(rules, n, value, phase=0):
    """Mathematical reader for a generated ordered delay."""
    bits = []
    for j in range(n):
        a = rules[(phase+j) % len(rules)]
        size = len(packet(a))
        slot = value & ((1 << size)-1)
        if slot:
            bits.append(f"{slot:0{size}b}"[::-1][:len(a)])
        value >>= size
    return "".join(bits)


def compact(rules, word, phase=0):
    """Compact.data. The physical pop claim also needs a suffix starting with 00."""
    if len(binary(word)) < 2 or not rules or not 0 <= phase < len(rules):
        raise ValueError("provide a program, a valid phase and at least two live inputs")
    if any(rules[(phase+j) % len(rules)] != "1" for j in range(2)):
        raise ValueError("the first two appendants must both be 1")
    return [(3, word[0] == "0"), (11, word[1] == "0"),
            *ordered(rules, word[2:], (phase+2) % len(rules), 16)]


def probes(code):
    """Physical windows for generated marks, final contact, two pops and conditional."""
    j, t = width(code), 1854
    result = []
    for k, b in code:
        result += [(t+r, j+t+r-i, 1) for r, i in ((905, 1210), (1854, 2472), (3247, 4341))]
        t += 6467 + 415170*k + (0 if b else 3060*k)
        j -= 8649 + 555930*k
    t = arrival(code)
    result.append((t, t-12, 32))
    result.extend((t+i, t+i-8, 1) for i in range(4))
    result.extend([(t+8, t-1, 4), (t+13, t+3, 1), (t+15, t+3, 1)])
    return result


def replay(code, backend="auto", *, flips=()):
    """Full ordinary forward orbit via orbit_fast. Optional flips are diagnostics."""
    if not EXE.is_file():
        raise RuntimeError("build orbit_fast for full weighted replay")
    return sample(initial(code), probes(code), backend, flips=flips)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("slots", nargs="*", help="one K,B pair per weighted input")
    parser.add_argument("--write", type=Path, help="write the binary row starting at site -12")
    parser.add_argument("--run", action="store_true", help="evolve the full row through arrival+15")
    args = parser.parse_args()
    code = [tuple(map(int, slot.split(","))) for slot in args.slots]
    print("patch", -12, width(code)+2520)
    print("age", age(code), "delay", delay(code), "arrival", arrival(code))
    if args.write:
        args.write.write_text(initial(code).data+"\n")
    if args.run:
        engine, results = replay(code)
        print(engine, "ordinary orbit")
        for (t, x, _), value in zip(probes(code), results, strict=True):
            print(t, x, value)


if __name__ == "__main__":
    main()
