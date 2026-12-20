"""Fine weighted delays, an arbitrary mixed queue and its physical quotient pulse."""

from argparse import ArgumentParser

from research.general.lamp_stop.octave_half import SEED
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool.quotient_delay import (
    CODE, _check, _invert, delay, fields, layers, nand, pack,
)


def dense(word):
    return [(1 << i, b == "0") for i, b in enumerate(binary(word))]


def padding(code):
    _check(code)
    return 29*(2759 + 6467*len(code) + 4613*sum(k for k, _ in code)) % 68


def width(code):
    return 8649*(len(code)+padding(code)) + 6177*sum(k for k, _ in code)


def age(code):
    """Earliest arrival in units of 68 ticks."""
    ticks = 2759 + 6467*(len(code)+padding(code)) + 4613*sum(k for k, _ in code)
    assert ticks % 68 == 0
    return ticks//68


def arrival(code):
    return 68*age(code) + 34*delay(code)


def contact(code):
    return 146 + 68*(age(code) + delay(code)//2)


def chunks(code):
    """Pace.signal in east-to-west order. Each emitted word is packed west first."""
    tail = [(0, False)] * padding(code)
    yield CODE["high"]
    yield 2472, nand(0)[30]
    p = 46
    for k, b in [*code, *tail]:
        yield 2472, nand(b)[p % 34]
        yield 1194, layers(1)[(p+16) % 34]
        p += 29
        for _ in range(k):
            yield 6177, _invert(p % 34)
            p += 45
        yield 1194, layers(1)[p % 34]
        yield 3789, fields("1")[(p+13) % 34]
        p += 32
    assert (p+13) % 34 == 30
    yield 1194, layers(1)[p % 34]


def signal(code):
    """Packed Pace.signal with the least significant bit at site 0."""
    return pack(chunks(code))


def board(code):
    """Packed Halve.board with the least significant bit at site -164."""
    return (signal(code) << 164) | SEED


def initial(code):
    return Row(f"{board(code):0{164+1194+width(code)+2521}b}"[::-1], -164)


def probes(code):
    j, t = 1194+width(code), 1854
    result = []
    for k, b in code:
        result.extend((t+r, j+t+r-i, 1) for r, i in ((905, 1210), (1854, 2472), (3247, 4341)))
        t += 6467 + 4613*k + (0 if b else 34*k)
        j -= 8649 + 6177*k
    a, f = arrival(code), contact(code)
    result.extend([(a, a, 49), (f, f-164, 14), (f, f-156, 1)])
    return result


def replay(code, backend="auto"):
    if not EXE.is_file():
        raise RuntimeError("build orbit_fast for full replay")
    return sample(initial(code), probes(code), backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="dense mixed word, first bit at the head")
    parser.add_argument("--run", action="store_true", help="run the full weighted and division circuit")
    args = parser.parse_args()
    code = dense(args.word)
    print("patch", -164, width(code)+3714)
    print("arrival", arrival(code), "contact", contact(code), "site", contact(code)-156)
    if args.run:
        engine, results = replay(code)
        print(engine, "ordinary orbit")
        for (t, x, _), value in zip(probes(code), results, strict=True):
            print(t, x, value)


if __name__ == "__main__":
    main()
