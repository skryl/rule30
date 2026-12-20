"""Replay the two-speed front and five-state launch on ordinary Rule 30.

The row compiler transforms constant instruction words only. It never
evaluates the register or computes its clocked output. The forward orbit
runner supplies every reading, including optional single-cell trials.
"""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_fifteen import iterate, masks
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PLUS = int(
    "18586BB426B69601DE27ABB3C9361171E0C292E3BF8545C7830A4B8FF94ED2C469ADA588D35FD2C469B68F767"
    "926C22E3C18545C7830A4C3A1120931026BFA6204D6D2C469B68F767901EBA9BC18525C760C2A2E3C18525C760", 16)
MINUS = int(
    "18586BB426B69601DE27ABB3C80F570F949EAECF203D40C45F0A8B8EFE15171D830A8B8FF94ED2C03BC4F5767"
    "949EAECF203D6E20B00A4C3B06149877F0A8B8FF94ED2C469B68F767901EADB3CA4F5767901EADB3CBDDBEE1DF", 16)
CODES = (2, 5, 9, 11, 1)
EMIT = (0x243037, 22, "22212002121022")
BRANCH_REST = (0x2B8, 11, "21212121")
TRI = (0x1D39F, 17, "212121212102")
SWAP = (0x18EF0, 18, "212121212121")
ADAPTER = (0x6DEE0, 19, PULSE[:4])


def _pins(p, q):
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected two bits")
    return 4 | (1-p) | ((1-q) << 1)


def initial(p: int, q: int, k: int) -> Row:
    """Two input pins, a balanced prefix and one periodic exterior."""
    if k < 1:
        raise ValueError("expected a positive number of groups")
    u, v = (_prepare(PULSE[:5], w, 713) for w in (PLUS, MINUS))
    pair = u | (v << 713)
    frame = _pins(p, q) | (_prepare("2", ADAPTER[0], 19) << 3)
    frame |= sum(pair << (22+1426*i) for i in range(2*k))
    n = 22+2852*k
    return Row(f"{frame:0{n}b}", 1-n, f"{v:0713b}"[::-1])


def monitor(row: Row, count: int, *, flip=False, backend="auto"):
    """Read the AND contact and subsequent clocked highs or lows."""
    if count < 1:
        raise ValueError("expected a positive observation count")
    windows = [(1, -1, 1)] + [(5+1995*j, -16-857*j, 1) for j in range(1, count+1)]
    engine, data = sample(row, windows, backend, flip=(1, -1) if flip else None)
    return engine, "".join(data)


class _Compiler:
    """Apply all surrounding inverse histories in parallel, one ray at a time."""

    def __init__(self):
        self.word = 0
        self.width = 0
        self.depth = 0
        self.planes = (0, 0)

    def append(self, value: int, length: int, past: str):
        if self.depth:
            raw = 0
            for i, self.planes in enumerate(iterate(self.planes, value, length, self.depth)):
                raw |= (self.planes[1] >> (self.depth-1)) << i
        else:
            raw = value
        self.word |= raw << self.width
        self.width += length
        if past:
            self.planes = tuple((a << len(past)) | b for a, b in zip(self.planes, masks(past)))
            self.depth += len(past)

    def period(self) -> str:
        """Stop once the common tail is reached. Lock.sync bounds the search."""
        rounds, phase = divmod(self.depth, 15)
        target = masks(PULSE*rounds + PULSE[:phase])
        for _ in range(self.depth+1):
            if self.planes == target:
                word = _prepare(PULSE[:phase], MINUS, 713)
                return f"{word:0713b}"[::-1]
            self.append(MINUS, 713, "")
        raise ValueError("inverse carry did not synchronize")


@lru_cache(maxsize=12)
def stock(commands: str) -> tuple[int, int, str]:
    """Compile one program for all five input states, ending in pure MINUS."""
    if not commands or set(commands)-set("01"):
        raise ValueError("expected a nonempty binary command string")
    compiler = _Compiler()
    for bit in commands:
        for item in (EMIT, BRANCH_REST, TRI, SWAP, TRI, SWAP):
            compiler.append(*item)
        for _ in range(161):
            compiler.append(*TRI)
        compiler.append(0x570+int(bit), 12, "21212121")
    compiler.append(*EMIT)
    compiler.append(*ADAPTER)
    period = compiler.period()
    return compiler.word, compiler.width, period


def register(state: int, commands: str) -> Row:
    """Prepare a literal input row with all five-state rounds and infinite stock."""
    if state not in range(5):
        raise ValueError("expected a register state in 0..4")
    bits, width, period = stock(commands)
    n = width+6
    return Row(f"{(bits << 6) | (CODES[state] << 2):0{n}b}", 1-n, period)


def contact(i: int) -> tuple[int, int]:
    return 14+2010*i, -13-842*i


def watch(j: int) -> tuple[int, int]:
    return 18+1995*j, -28-857*j


def observe(row: Row, k: int, *, stop=None, flip=None, backend="auto"):
    """Return all emitted operands followed by the fixed monitor after launch.

    With k blocks, monitor indices start at ceil(134*k/133) and end at
    stop (default 2*k). A flip changes a contact just after its reading.
    """
    start = (134*k+132)//133
    end = 2*k if stop is None else stop
    if k < 1 or end < start or (flip is not None and flip not in range(k+1)):
        raise ValueError("invalid program length, stop or contact")
    windows = [(*contact(i), 1) for i in range(k+1)]
    windows += [(*watch(j), 1) for j in range(start, end+1)]
    engine, bits = sample(row, windows, backend,
                          flip=contact(flip) if flip is not None else None)
    return engine, "".join(bits[:k+1]), "".join(bits[k+1:])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="?", default="000", help="binary program")
    args = parser.parse_args()
    k = len(args.commands)
    print("p q  AND and subsequent samples  runner")
    for p, q in product((0, 1), repeat=2):
        engine, bits = monitor(initial(p, q, k), 2*k)
        print(f"{p} {q}  {bits:26}  {engine}")
    print("state  emitted  monitor  runner")
    for state in range(5):
        engine, emitted, seen = observe(register(state, args.commands), k)
        print(f"{state:5}  {emitted:7}  {seen:7}  {engine}")


if __name__ == "__main__":
    main()
