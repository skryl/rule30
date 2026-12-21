"""Add an unbounded lag to a three-bit register and follow its high bit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim_quarter as q
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

CODE = (136, 210, 212, 142, 392, 466, 468, 398)


class Write(NamedTuple):
    age: int
    source: int
    action: int
    edited_action: int | None


class Report(NamedTuple):
    engine: str
    arrival: int
    digit: int
    register: tuple[int, ...]
    updated: int
    writes: tuple[Write, ...]


def board(bits, phase, seed):
    """Only lengths, the chosen phase and the initial register set the patch."""
    src = counter.board(binary(bits))
    if seed not in range(8):
        raise ValueError("seed must be between 0 and 7")
    boot = reg.preload_columns(q.idle(phase), q.base(phase), f"{CODE[seed]:09b}")
    suffix = boot+q.phase(phase)+q.driver()
    patch = reg.preload(23+5*len(bits), 6+488*len(bits), suffix)
    return Row(patch+src.data, src.start-len(patch), src.left, src.right)


def value(word):
    """Bits at offsets 1, 2 and 8 of the nine-ray register, least first."""
    return ((word >> 1) & 3) | ((word >> 6) & 4)


def observe(bits, phase, seed, *, edit=False, backend="auto"):
    """The optional intervention repeats the run and flips one computed cell."""
    row = board(bits, phase, seed)
    n = counter.port(len(bits))+9717
    start = 6+488*len(bits)+q.base(phase)
    limit = (((len(bits)+1)//2)+1)//2
    windows = [(t, t-n-9, 12)
               for j in range(limit+1)
               for t in range(start+116*j, start+116*j+18)]
    engine, data = sample(row, windows, backend)
    lag = next(j for j in range(limit+1) if data[18*j][-2:] != "00")
    arrival = start+116*lag
    digit = int(data[18*lag][-2] == "0")
    registers = tuple(value(int(data[18*j][:10], 2)) for j in range(lag+1))
    words = [int(s[:10], 2) for s in data[18*lag:18*lag+18]]
    other = None
    if edit:
        # At age 8 the sampler reports the unmodified state first.
        _, second = sample(row, windows, backend, flip=(arrival+8, arrival-n))
        other = [int(s[:10], 2) for s in second[18*lag:18*lag+18]]
    writes = tuple(Write(t, (words[t] >> 8) & 1,
                         (words[t] ^ words[t+1]) >> 9,
                         (other[t] ^ other[t+1]) >> 9 if edit else None)
                   for t in range(8, 17) if not words[t] & 128)
    return Report(engine, arrival, digit, registers, value(words[8]), writes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("phase", type=int, choices=(0, 1))
    parser.add_argument("seed", type=int, choices=range(8))
    parser.add_argument("--edit", action="store_true", help="compare a single high-bit flip")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = observe(args.bits, args.phase, args.seed, edit=args.edit, backend=args.backend)
    print(result)
    k = args.bits.count("1")
    lag, e = divmod((k+1)//2+args.phase, 2)
    values = tuple((args.seed+j) % 8 for j in range(lag+1))
    mask = 4 if (k % 2 or e) and not values[-1] & 2 else 0
    if (result.register, result.digit, result.updated) != (values, e, values[-1] ^ mask):
        raise SystemExit("incorrect arithmetic")
    if not all(w.source == w.action and w.action != w.edited_action for w in result.writes):
        raise SystemExit("incorrect register write")
    for lo, hi in ((8, 12), (12, 15), (15, 17)):
        if not any(lo <= w.age < hi for w in result.writes):
            raise SystemExit("missed a write window")


if __name__ == "__main__":
    main()
