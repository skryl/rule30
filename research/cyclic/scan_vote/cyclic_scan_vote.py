"""A 15-tick Rule 30 majority relay with two independent fresh inputs."""

from argparse import ArgumentParser

from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

BASE = 0x6013062C
DRIVE = "032130302111212"


def header(a, b, e):
    if any(v not in (0, 1) for v in (a, b, e)):
        raise ValueError("expected three bits")
    return BASE | (a << 19) | (b << 22) | (e << 32)


def commands(text):
    if len(binary(text)) % 2:
        raise ValueError("expected pairs of bits")
    return tuple((int(text[i]), int(text[i+1])) for i in range(0, len(text), 2))


def prepare(pins, target):
    """Return the same number of cells ending at j−2 as in the target.

    The desired row ends at j−15k−2, including that final high.
    The rightmost len(target)−30k target cells are then exact.
    No data input is passed to this function.
    """
    if not binary(target).endswith("1") or len(target) < 30*len(pins)+1:
        raise ValueError("need a final high and 30 extra cells per relay")
    width = len(target)
    for a, b in reversed(pins):
        n = width-31
        lower = _inverse(target[:-1], 15, DRIVE)[-n:] if n else ""
        target = lower+f"{header(a, b, 0):033b}"[::-1][:31]
    return target


def proof(a, b, e):
    """Recheck the finite cone used in the kernel calculation."""
    x = header(a, b, e)
    words = [x]
    for _ in range(15):
        x ^= (x >> 1) | (x >> 2)
        words.append(x)
    if "".join(str(z & 3) for z in words[:-1]) != DRIVE:
        raise AssertionError("control-dependent western pair")
    if words[-1] & 7 != 1+4*int(a+b+e >= 2):
        raise AssertionError("majority")
    return words


def replay(text, source, *, target="010111001011", tail="0", backend="auto", flip=None):
    """Only physical samples, then check the recurrence against the read pins."""
    pins = commands(text)
    if source not in (0, 1) or not binary(target).endswith("1"):
        raise ValueError("expected a source bit and a target ending in one")
    if flip is not None and not 0 <= flip < len(pins):
        raise ValueError("unknown relay")
    n = len(pins)
    west = prepare(pins, "0"*(30*n)+target)
    row = Row(west+"0"+str(source), -len(west)-1, "0", tail)
    queries = [(15*i, -15*i-32, 33) for i in range(n)]
    queries.append((15*n, -15*n-1-len(target), len(target)+2))
    edit = (15*flip, -15*flip) if flip is not None else None
    name, rows = sample(row, queries, backend, flip=edit)
    live = [source]
    for i, ((a, b), z) in enumerate(zip(pins, rows)):
        if int(z[::-1], 2) != header(a, b, live[-1]):
            raise AssertionError(("missing stage", i))
        current = int(z[32]) ^ (i == flip)
        live.append(int(int(z[19])+int(z[22])+current >= 2))
    if rows[-1] != target+"0"+str(live[-1]):
        raise AssertionError(("terminal row", rows[-1]))
    return name, live


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("pins", nargs="?", default="011000011110")
    p.add_argument("--source", type=int, default=1)
    p.add_argument("--tail", default="0")
    p.add_argument("--flip", type=int)
    args = p.parse_args()
    engine, history = replay(args.pins, args.source, tail=args.tail, flip=args.flip)
    print(engine)
    for t, bit in enumerate(history):
        print(f"Tick {15*t}    site {-15*t}    {bit}")
