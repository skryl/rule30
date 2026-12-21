"""Two 24-tick instructions run indefinitely on one Q background.

The initial phase sets the first instruction. The subsequent phase bit,
register values and writes are observed on an unedited physical orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import Q, _feed
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_resume import CODE
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PLATE = (7132, 23516)
INSTRUCTION = ("002020122012121212121202", "020212002122212002120200")
WIND = f"{0xf8ba8:020b}"


def move(b, c, u):
    """Decode the action on the three low quotient digits."""
    return (u-1+6*c if b else 4+2*c+(4*c-1)*u) % 8


def write(b, c, u):
    """The raw transition of the fifth cell at offset 6 or 4."""
    high = bool(u & 4)
    return (bool(c) or high) if b else (not c or high != bool(u & 1))


def verify():
    """Check both phases, the 16 low words and the order effect."""
    if PLATE[0] ^ PLATE[1] != 1 << 14:
        raise AssertionError("more than one phase cell")
    for b, cmd in enumerate(INSTRUCTION):
        out, after = _feed(17, PLATE[b], map(int, Q*2))
        if after != PLATE[1-b] or "".join(map(str, out)) != cmd:
            raise AssertionError("wrong physical instruction")
        for i, word in enumerate(CODE):
            c, u = divmod(i, 8)
            nxt = move(b, c, u)
            if feed(word, cmd) & 15 != CODE[8*c+nxt]:
                raise AssertionError("wrong action")
            mid = feed(word, cmd[:6 if b else 4])
            if bool(mid & 4) != (c == b) or bool(mid & 12) != write(b, c, u):
                raise AssertionError("wrong control or write")
            if move(1-b, c, nxt) != (3+2*b+(4*c-1)*u) % 8:
                raise AssertionError("wrong order effect")


def board(phase, seed, width):
    """Install the finite register once between two fixed exteriors."""
    if phase not in (0, 1) or width < 5 or not 0 <= seed < 1 << width:
        raise ValueError("need a phase bit and a register with at least five cells")
    return Row(f"{seed:0{width}b}{PLATE[phase]:017b}", -16-width, "0", WIND)


@dataclass(frozen=True)
class Beat:
    index: int
    phase: int
    tag: int
    quotient: int
    raw: int
    changed: bool


def replay(phase=0, seed=0, width=64, beats=16, *, backend="auto"):
    """Sample both possible write dates on every beat and the next full state."""
    if beats < 1:
        raise ValueError("need at least one beat")
    row = board(phase, seed, width)
    dates = [24*i+d for i in range(beats) for d in (0, 4, 5, 6, 7)]
    dates.append(24*beats)
    windows = [(t, t-width-16, width+17) for t in dates]
    engine, results = sample(row, windows, backend)
    data = dict(zip(dates, (int(s, 2) for s in results)))
    mask = (1 << width)-1
    observed = []
    for i in range(beats):
        t = 24*i
        if data[t] != (seed << 17) | PLATE[phase]:
            raise AssertionError(("lost register or plate", i))
        c, u = divmod(CODE.index(seed & 15), 8)
        gate = t+(6 if phase else 4)
        if bool(data[gate] & (1 << 19)) != (c == phase):
            raise AssertionError(("lost tag read", i))
        changed = bool((data[gate] ^ data[gate+1]) & (1 << 21))
        if changed != write(phase, c, u):
            raise AssertionError(("wrong write", i))
        observed.append(Beat(i, phase, c, u, seed, changed))
        seed = feed(seed, INSTRUCTION[phase]) & mask
        if seed & 15 != CODE[8*c+move(phase, c, u)]:
            raise AssertionError(("wrong quotient", i))
        phase ^= 1
    if data[dates[-1]] != (seed << 17) | PLATE[phase]:
        raise AssertionError("wrong final state")
    return engine, observed


def logic(phase, tag, payload=0, repeats=3, *, backend="auto"):
    """Observe OR, tag AND NOT phase, and the simultaneous NOR pair."""
    if tag not in (0, 1) or payload not in (0, 1) or repeats < 1:
        raise ValueError("need two bits and a positive repetition count")
    row = board(phase, 14+tag+16*payload, 8)
    dates = [384*j+48+d for j in range(repeats) for d in (0, 1)]
    engine, raw = sample(row, [(t, t-24, 8) for t in dates], backend)
    for j in range(repeats):
        first, second = (int(z, 2) for z in raw[2*j:2*j+2])
        if (first >> 4) & 1 != payload ^ (tag | phase):
            raise AssertionError(("OR", j))
        if (second >> 4) & 1 != payload ^ (tag & (1-phase)):
            raise AssertionError(("AND NOT", j))
        if not payload and not j % 2 and first >> 6 != 3*int(not (tag | phase)):
            raise AssertionError(("paired NOR", j))
    return engine, raw


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--beats", type=int, default=16)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    verify()
    name, run = replay(args.phase, args.seed, args.width, args.beats, backend=args.backend)
    print(name)
    for item in run:
        print(item)
