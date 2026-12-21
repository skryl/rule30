"""A nine-bit register and the release of a generated NOR result.

A common 21-bit clock drives 512 consecutive payloads. The observer reads
five consecutive ticks on a moving ray. The optional western board emits
a fresh M marker using a result of two consecutive register updates.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse import prepare
from research.general.grid_revisit.grid_revisit_majority_rotor import tiles
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES, unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

CLOCK = 0x2F12D400
TURN = 128
PERIOD = 4096
LAST = 1924
HEAD = 0x20ce5c6af47e23161153f90e51607d12500d8a0762dcae9170aec4dae129bc5c19a79042eb9cb6a930022c9902a8ad23d
Q = "200212201220"
BEFORE = (
    "222121212121220121221212121222020202002122001220122021220021202021212121"
    "212122020202020212220202121220002020122012202121222012212121212020202020"
    "201222220212121212122021221212020202020202020202020202020020201222012121"
    "200212222012212121222121200012200020201222121200002122120021221200212122"
    "121220202121221212122202121212121212121212002122212122202001212201220200"
    "202121222020202120121212122020212122120020212121212122121212012200122020"
    "212212002121200212121212121212121202002122000202122212122000212212020202"
    "021201212002122120121212"
)


def seed(word):
    """Least significant bit at initial site zero."""
    if not 0 <= word < 512:
        raise ValueError("a nine-bit integer is required")
    return Row(f"{CLOCK | word:030b}"[::-1], 0)


@lru_cache(maxsize=1)
def dates():
    """The first all-zero date by word, via packed independent trajectories."""
    lanes = sum((CLOCK | v) << (32*v) for v in range(512))
    mask = sum((2**30-1) << (32*v) for v in range(512))
    remaining = sum(1 << (32*v) for v in range(512))
    hit = [None]*512
    for t in range(LAST+1):
        z = lanes | (lanes >> 1)
        z |= z >> 2
        z |= z >> 4
        fresh = remaining & ~(z | (lanes >> 8))
        remaining ^= fresh
        while fresh:
            i = fresh.bit_length()-1
            hit[i//32] = t
            fresh ^= 1 << i
        lanes = (lanes ^ (lanes >> 1 | lanes >> 2)) & mask
    if remaining or len(set(hit)) != 512:
        raise AssertionError("the 512 blank windows must all exist and have distinct dates")
    return tuple(hit)


def test_word(word, query, *, cycle=0, backend="auto"):
    """Use the same observation schedule on every possible input."""
    if not 0 <= query < 512 or cycle < 0:
        raise ValueError("invalid query or cycle")
    t = dates()[query] + cycle*PERIOD
    engine, values = sample(seed(word), [(t+i, t+i, 1) for i in range(5)], backend)
    return engine, t, "".join(values)


def orbit(word, turns=32, *, rewrite=False, backend="auto"):
    if turns < 0:
        raise ValueError("expected a nonnegative number of turns")
    probes = [(TURN*i, TURN*i, 9) for i in range(turns+1)]
    change = (TURN, TURN+6) if rewrite else None
    engine, frames = sample(seed(word), probes, backend, flip=change)
    return engine, tuple(int(w[::-1], 2) for w in frames)


def plate(a, b, suffix=""):
    """Only sites -22 and -21 are variable. The suffix uses increasing ray order."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two Boolean inputs are required")
    head = HEAD | (b << 21) | (a << 22)
    target = tiles("11010000") + unscan(7*Q, binary(suffix))
    raw = f"{0x36:08b}"[::-1] + unscan("0", target)
    terminal = unscan(BEFORE, raw[1:])
    return Row(terminal[::-1]+f"{head:0386b}", -522-len(suffix))


@dataclass(frozen=True)
class Result:
    first: int
    second: int
    trit: int
    marker: int
    suffix: str


def release(a, b, suffix="10011", *, first=False, second=False, backend="auto"):
    """Interventions happen after the recorded 128- and 256-tick observations."""
    flips = ([(128, 105)] if first else []) + ([(256, 232)] if second else [])
    windows = [(128, 105, 1), (256, 232, 1), (528, 143, 2)]
    if suffix:
        windows.append((613, 91-len(suffix), len(suffix)))
    windows += [(t, t-522, 2) for t in range(613, 625)]
    engine, data = sample(plate(a, b, suffix), windows, backend, flips=flips)
    trits = "".join(str(min(int(z, 2), 2)) for z in data[-12:])
    marker = next((i for i, code in enumerate(TRACES) if trits.startswith(code)), None)
    if marker is None:
        raise RuntimeError("no M release")
    return engine, Result(int(data[0]), int(data[1]), min(int(data[2], 2), 2),
                          marker, data[3][::-1] if suffix else "")


def cascade(a, b, operands, *, first=False, second=False, backend="auto"):
    """The release supplies the initial command. Only the operand stock is retained."""
    suffix = prepare(0, binary(operands)).data[:-16][::-1]
    flips = ([(128, 105)] if first else []) + ([(256, 232)] if second else [])
    probes = [(655+1063*k, 72-536*k, 1) for k in range(len(operands)+1)]
    engine, data = sample(plate(a, b, suffix), probes, backend, flips=flips)
    return engine, "".join(data)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", type=int, default=85)
    parser.add_argument("--query", type=int)
    parser.add_argument("--cycle", type=int, default=0)
    parser.add_argument("--nor", nargs=2, type=int, metavar=("A", "B"))
    parser.add_argument("--nand", help="send the NOR result into this NAND program")
    parser.add_argument("--first", action="store_true")
    parser.add_argument("--second", action="store_true")
    args = parser.parse_args()
    try:
        if args.nand is not None:
            if not args.nor:
                parser.error("--nand requires two --nor inputs")
            print(*cascade(*args.nor, args.nand, first=args.first, second=args.second))
        elif args.nor:
            print(*release(*args.nor, first=args.first, second=args.second))
        elif args.query is not None:
            print(*test_word(args.word, args.query, cycle=args.cycle))
        else:
            name, frames = orbit(args.word)
            print(name, "tick", "word (LSB at site t)")
            for i, v in enumerate(frames):
                print(i*TURN, f"{v:09b}"[::-1], v)
    except ValueError as exc:
        parser.error(str(exc))
