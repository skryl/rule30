"""Exact raw ripple adder. The initial tape depends on the two summands only."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_clock_rail_beat_gate import idle
from research.general.lamp_stop.quint_wake import PATCH, TILE, bits, rail
from research.general.orbits.orbits import sample
from research.hidden_tile.restart.hidden_tile_restart import _inverse

STOCK = bits(TILE, 60)
MASK = (0x80000048, 0, 0x308)
TICKS = (2160, 2340, 2160)


def field(i, n):
    """Ordinary background on [i,i+n), with phase zero at the origin."""
    return (STOCK*(n//60+2))[i % 60:i % 60+n]


def inverse(goal, drive):
    """Recover only the requested sites. Extra western padding is immaterial."""
    return _inverse(goal, len(drive), drive)[-len(goal):]


@lru_cache(maxsize=3)
def word(pair):
    """Prepare a local command and its shared history, without a carry input."""
    ticks = TICKS[pair]
    drive = "".join(str(idle(t+4, t-1255)+2*idle(t+4, t-1254))
                    for t in range(1255))+"30303"
    mark = int((STOCK+PATCH[1][0][:5])[::-1], 2)
    width = ticks+780
    goal = field(5-width, width-65)+bits(mark ^ (MASK[pair] << 1), 65)
    entry = inverse(goal, drive)

    # The drive on the next inverse boundary lies entirely west of the
    # live input. Fill its cone using only this entry and the idle stock.
    column = int((entry+field(-1255, 2*ticks+2-width))[::-1], 2)
    pairs = []
    for _ in range(ticks):
        pairs.append(str(column & 3))
        column ^= (column >> 1) | (column >> 2)
    return entry, "".join(pairs)


def digits(a, b):
    """Choose a local command per digit, least significant bit first."""
    if not a or len(a) != len(b) or set(a+b)-{"0", "1"}:
        raise ValueError("expected two equally wide nonempty binary strings")
    return tuple(int(u)+int(v) for u, v in zip(a[::-1], b[::-1], strict=True))


def tape(a, b):
    """Assemble the operand strip on the west side of the incoming pair."""
    suffix, total = "", 0
    for n, p in enumerate(reversed(digits(a, b)), start=1):
        entry, drive = word(p)
        total += TICKS[p]
        # Radius 5*T+16 of the eventual pair, rounded up to one full period.
        size = 780*n+5*total+60
        width = size-1675-len(entry)
        goal = field(-1675-width, width-len(suffix))+suffix
        suffix = inverse(goal, drive)+entry
    return suffix


def load(a, b, carry=0):
    if carry not in (0, 1):
        raise ValueError("expected an input carry bit")
    west = tape(a, b)
    return rail(-1675-len(west), west+field(-1675, 1675)+PATCH[1][carry])


def windows(a, b):
    """One fixed relative tap per digit, followed by the final carry."""
    t, j = 0, 0
    for p in digits(a, b):
        yield t+1352, j-380, 1
        t += TICKS[p]
        j -= 780
    yield t, j+75, 1


def run(a, b, carry=0, *, backend="auto"):
    """Read only Rule 30 cells. Return the full binary answer, high bit first."""
    engine, values = sample(load(a, b, carry), windows(a, b), backend)
    return engine, "".join(reversed(values))


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("a", nargs="?", default="10110100")
    cli.add_argument("b", nargs="?", default="01011101")
    cli.add_argument("--carry", type=int, choices=(0, 1), default=0)
    args = cli.parse_args()
    backend, actual = run(args.a, args.b, args.carry)
    print(backend, args.a, "+", args.b, "+", args.carry, "=", actual)
    print("digit   tick     site  bit")
    for k, ((t, j, _), v) in enumerate(zip(windows(args.a, args.b), reversed(actual), strict=True)):
        print(f"{k:5} {t:6} {j:8} {v:>4}")


if __name__ == "__main__":
    main()
