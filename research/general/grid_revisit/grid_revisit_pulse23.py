"""A mixed counter drives parallel gates on two fresh operand streams.

The original Rule 30 observation times are exponential. A single exact
rewind normalizes every candidate epoch to one short forward simulation.
The end marker selects the reported epoch. Only a separate diagnostic
changes one sampled result.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_twin_opposed import _retime
from research.bobbin.relay.bobbin_relay_shadow import move
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PULSE = "02002121212121212121212"
OPS = {
    "+": (78, 0x163A614C3E56D2AB9554, "2"),
    ".": (13, 0x1554, "1212"),
    "-": (13, 0x1554, "1212"+PULSE),
}
HEADER = 0x47987AD026A8B559AAAF
# GridRevisitPulse23Logic.word, entry 4*a + 2*b + phase.
WORDS = (
    0xc7987ad9d8a297416552bb22ccd8e09734f2fe6871ed041cfd077ae1f1bca9d3b50553aabd63a614c3e56d2ab9554,
    0xc7987ad9df40ae5ad74d436b8cf4b0d67f9ff38af0749741e97b7096e7ebb87baa0553aabd63a614c3e56d2ab9554,
    0xc7987ad026a8b559aab09180e7e2f088008cfec89ca0378e1626239121d63a0fd2787bd8b01b4614c3e56d2ab9554,
    0xc7987ad026a8b559aa0931ec0e4a83369f0955d79e2d877764928590a2df44af3d460df3a4e54614c3e56d2ab9554,
    0xc7987ad026ad84154e512aa9bfcf258645eee41f5dc81eb4f9ef6081df675ba41137822abd63a614c3e56d2ab9554,
    0xc7987ad026b0d7455326a96a812e48e636c6e85d08550ce54e6754e4d112178fe2fe3a2abd63a614c3e56d2ab9554,
    0xc7987ad026a8b559aab0f21e98bf855e2aa21f593d9e42fc1aff8cce65b64250758db49c62955299a1a0f397ab20f,
    0xc7987ad026a8b559aab0f21e98bf855e2aa06bcb921aafc17c235492e9e10a2260069db3fe16f1a5f9fc91dd432df,
)


@lru_cache(maxsize=1)
def addresses() -> tuple[tuple[int, int], ...]:
    """Find all tables on the eight local configurations, independent of data."""
    found = {}
    for t in range(8):
        values = [move(WORDS[2*(i % 4)+i//4], t) for i in range(8)]
        for d in range(2*t, 372):
            mask = sum(((v >> d) & 1) << j for j, v in enumerate(values))
            found.setdefault(mask, (t, d))
    return tuple(found[i] for i in range(256))


def check(pin: int, ops: str, a: str, b: str):
    if pin not in (0, 1) or set(ops)-OPS.keys():
        raise ValueError("expected one input bit and operations over +.-")
    if not a or len(a) != len(b) or set(a+b)-set("01"):
        raise ValueError("expected two nonempty bit strings of the same length")


def initial(pin: int, ops: str, a: str, b: str) -> Row:
    """The first character of each input string is in tile zero."""
    check(pin, ops, a, b)
    raw = sum(WORDS[4*int(x)+2*int(y)] << (372*i)
              for i, (x, y) in enumerate(zip(a, b)))
    return _row(pin, ops, raw, 372*len(a))


def _row(pin: int, ops: str, raw: int, length: int) -> Row:
    for cmd in reversed(ops):
        width, word, fee = OPS[cmd]
        raw = word | ((load(fee, raw) % (1 << length)) << width)
        length += width
    raw = (raw << 80) | HEADER | (pin << 79)
    return Row(f"{raw:0{length+80}b}", 1-length-80)


@dataclass(frozen=True)
class Door:
    marker: int
    operand: int
    carry: int
    total: int
    either: int
    neither: int


def door(pin: int, ops: str, stored: int, *, backend="auto",
         flip: int | None = None) -> tuple[str, tuple[Door, ...]]:
    """Read the marker-gated half adder until its first raw end bit.

    A trial toggles the generated command at ray +18 of a single epoch.
    Later physical times correspond to smaller epoch indices in this
    short replay. Use the trial to inspect the edited epoch only.
    """
    if stored not in (0, 1):
        raise ValueError("expected a stored bit")
    check(pin, ops, "0", "0")
    row = _row(pin, ops, WORDS[7-stored], 372)
    width = len(row.data)
    port = width-372
    cost = sum(len(OPS[c][2]) for c in ops)
    upper = len(ops)+1
    rewound = _retime(int(row.data, 2), width, cost+23*upper+3)
    launch = Row(f"{rewound:0{width}b}", row.start)
    requests = [(t+u, t+u-port-21, 10)
                for j in range(upper+1) for t in [23*j] for u in range(2)]
    override = None
    if flip is not None:
        if not 0 <= flip <= upper:
            raise ValueError("invalid epoch")
        t = 23*(upper-flip)
        override = t, t-port-18
    engine, words = sample(launch, requests, backend, flip=override)
    result = []
    for j in reversed(range(upper+1)):
        x, y = (list(map(int, w[::-1])) for w in words[2*j:2*j+2])
        result.append(Door(x[5], x[7], x[0], y[0], y[8], y[9]))
        if x[5]:
            return engine, tuple(result)
    raise ValueError("no marker found, check for subtraction at zero")


@dataclass(frozen=True)
class Result:
    count: int
    marker: str
    rows: tuple[int, ...]
    size: int

    def read(self, tick: int, ray: int) -> str:
        return "".join(str((self.rows[tick] >> (372*i+ray)) & 1)
                       for i in range(self.size))

    def gate(self, mask: int) -> str:
        if not 0 <= mask < 256:
            raise ValueError("expected an eight-bit truth table")
        return self.read(*addresses()[mask])


def replay(pin: int, ops: str, a: str, b: str, *, backend="auto",
           flip: tuple[int, int] | None = None) -> tuple[str, Result]:
    """Read all candidate pulse markers and all tiles on the same orbit.

    Use only on legal programs. In a diagnostic, flip=(epoch, tile)
    toggles the first result at +1 tick on ray 203 of that tile.
    """
    row = initial(pin, ops, a, b)
    size = len(a)
    width = len(row.data)
    port = width-372*size
    cost = sum(len(OPS[c][2]) for c in ops)
    upper = len(ops)+1
    horizon = cost+23*upper+3
    rewound = _retime(int(row.data, 2), width, horizon)
    launch = Row(f"{rewound:0{width}b}", row.start)
    requests = []
    for j in range(upper+1):
        origin = horizon-cost-23*j
        for t in range(origin-1, origin-4, -1):
            requests.append((t, t+1-port, 2))
        for t in range(origin, origin+15):
            requests.append((t, t+1-width, 372*size))
    override = None
    if flip is not None:
        j, i = flip
        if not (0 <= j <= upper and 0 <= i < size):
            raise ValueError("diagnostic outside the sampled region")
        tick = horizon-cost-23*j+1
        override = tick, tick-(port+372*i+203)
    order = sorted(range(len(requests)), key=requests.__getitem__)
    engine, raw = sample(launch, (requests[i] for i in order), backend, flip=override)
    data = dict(zip(order, raw))
    for j in range(upper+1):
        pos = 18*j
        label = "".join("2" if data[i][0] == "1" else data[i][1]
                        for i in range(pos, pos+3))
        if label in ("102", "121", "212"):
            rows = tuple(int(data[i], 2) for i in range(pos+3, pos+18))
            return engine, Result(j, label, rows, size)
        if label != PULSE[:3]:
            break
    raise ValueError("no valid marker, check for subtraction at zero")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--program", default="++.-")
    parser.add_argument("--a", default="0011")
    parser.add_argument("--b", default="0101")
    args = parser.parse_args()
    for pin in (0, 1):
        runner, result = replay(pin, args.program, args.a, args.b)
        print(f"{runner} pin={pin} count={result.count} marker={result.marker}")
        print("  ray 203 at ticks 0, 1, 2", *(result.read(t, 203) for t in range(3)))
        print("  carry and sum at tick 14", result.read(14, 141), result.read(14, 142))
        _, records = door(pin, args.program, 0)
        print("  separate half adder, last epoch", records[-1])


if __name__ == "__main__":
    main()
