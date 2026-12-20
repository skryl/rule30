"""Read a signed register with live conditional reloads in Rule 30.

One ordinary accelerated forward run checks all requested pairs and zero
contacts on a finite common rewind. This traverses command boundaries in
reverse order. The same cells occur on the original row at the increasing
exponential dates proved in GridRevisitClockRailParityCrossDispatchRun.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail import fill
from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_twin_opposed import _retime
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    BEFORE, END, H, HEAD, PULSE, _decode, _prepare, program,
)
from research.bobbin.relay.bobbin_relay_shadow import move
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Record:
    width: int
    length: int
    first: int
    second: tuple[int, int]
    early: str
    recent: str

    def field(self, bit: bool, tail: int, size: int) -> int:
        suffix = load(self.recent, tail) % (1 << size)
        strip = self.second[bit] | (suffix << self.length)
        word = load(self.early, strip) % (1 << (size+self.length))
        return self.first | (word << self.width)


# Literal records in GridRevisitClockRailParityCross{Pass,Drain}{Stock,Bits}.
PASS = Record(
    772, 1018,
    int(
        "469ada588d37f4b11a6bfa588d37f4b1469bfa5961901eaecf2f76fb8760c292e3fe53b4b11a6da3"
        "dd9e407aea6f06161aed09ada58a34d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0"
        "614971a81bfa633bf1feb87cbddbee1df", 16),
    (
        int(
            "14971a81bfa633bf1feb87cbddbee1dfc2c35da135fd2c677e3fd70f949eadc416014971a81bfa58"
            "a34db47bb3ca03d5d9e49b08b8ff94ed2c469b68f7679407abb3cbddbee1d0890498a34d7f4c51a6"
            "da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135fd31469b68f7679407ab6"
            "cf2f76fb8760c2a", 16),
        int(
            "14971a81bfa633bf1feb87cbddbee1dfc2c35da135fd2c677e3fd70f949eadc416014971a81bfa58"
            "a34db47bb3ca03d5d9e49b08b8ff94ed2c469b68f7679407abb3cbddbee1d0890498a34d7f4c51a6"
            "da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135fd31469b68f7679407ab6"
            "cf2f76fb8760c29", 16),
    ),
    "2121210212020212121210212020212121210212020212121210212020212121210212020212121210212020",
    "210212020212121"*8 + "210212",
)

DRAIN = Record(
    1024, 1461,
    int(
        "bfa588d37f4c51a6fe9628d37f4c51a6bfa633bf1feb6cf203d40c45f0a930ec18517911a6fe9658"
        "6407adc416014971ff29da588d35fd2c03bc4f5767926c22e3c18517911a6fe96586407adc416014"
        "9874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf"
        "1feb87cbddbee1df", 16),
    (
        int(
            "80f5d4de0c292e35037f4c677e3fd70f97bb7dc3b061525c6a06fe98cefc7fae1f280f56e20b00a4"
            "c3a1120931026a65133e527a8188be1525c74224126204d6d2c677e3fd6e20b00a4b8ec18517911a"
            "6bfa588d36d1eecf24d845c7830a2f2234dfd2cb0c80f56d9e407a8188be161aed09afe96204d7f4"
            "b2c3203d6e20b00a4c3a1120931026a65133e527a8188be15171ff29da588d3532899f2f76fb8760"
            "c2a4b8d40dfd319df8ff5b67901eae1f280f5d4de0c2a", 16),
        int(
            "80f5d4de0c292e35037f4c677e3fd70f97bb7dc3b061525c6a06fe98cefc7fae1f280f56e20b00a4"
            "c3a1120931026a65133e527a8188be1525c74224126204d6d2c677e3fd6e20b00a4b8ec18517911a"
            "6bfa588d36d1eecf24d845c7830a2f2234dfd2cb0c80f56d9e407a8188be161aed09afe96204d7f4"
            "b2c3203d6e20b00a4c3a1120931026a65133e527a8188be15171ff29da588d3532899f2f76fb8760"
            "c2a4b8d40dfd319df8ff5b67901eae1f280f5d4de0c29", 16),
    ),
    "1210212020212121210212020212121210212020212121210212020212121210212020212121210212020212121210212020",
    "212102120202121"*13 + "21210212",
)


@dataclass(frozen=True)
class Reload:
    extra: int
    base: int

    def __post_init__(self):
        if min(self.extra, self.base) < 0:
            raise ValueError("a reload needs two nonnegative counts")

    @property
    def trim(self):
        return 22*self.extra+10+29*self.base

    def block(self, tail: int, size: int) -> int:
        raw, width = program(self.extra, self.base)
        suffix = load(PULSE*self.trim, tail) % (1 << size)
        stock = _prepare(BEFORE, raw | (suffix << width), width+size)
        strip = 0x44895DCDF6 | (stock << 44)
        return (1 | (fill(strip, 2) << 2)) % (1 << (H+width+size))


Op = str | Reload


@dataclass(frozen=True)
class Boundary:
    port: int
    spent: int

    def advance(self, cmd: Op):
        if isinstance(cmd, Reload):
            width = 1300+2932*cmd.extra+3493*cmd.base
            return Boundary(self.port+width, self.spent+15*cmd.trim-12)
        if cmd not in ("+", "-", "."):
            raise ValueError("expected '+', '-', '.', or a Reload")
        return Boundary(self.port+4275, self.spent+517)

    def probe(self, cmd: Op) -> tuple[int, int]:
        """Inverse depth and ray of the raw nonzero contact."""
        if isinstance(cmd, Reload):
            return self.spent+1, self.port
        return self.spent+89, self.port+771

    def physical(self, cmd: Op) -> tuple[int, int]:
        """Original exponential date and signed site, without any rewind."""
        d, p = self.probe(cmd)
        t = (1 << (self.advance(cmd).port+772))-d
        return t, t-p


def boundaries(j: int, ops: tuple[Op, ...]) -> list[Boundary]:
    if j < 0:
        raise ValueError("expected a nonnegative input")
    out = [Boundary(1300+2932*j, 0)]
    for cmd in ops:
        out.append(out[-1].advance(cmd))
    return out


def initial(j: int, ops: tuple[Op, ...]) -> Row:
    """A finite prefix covering every ray used by the given commands."""
    cuts = boundaries(j, ops)
    data = size = 0
    for cmd in reversed(ops):
        if isinstance(cmd, Reload):
            data = cmd.block(data, size)
        else:
            data = PASS.field(cmd == "+", DRAIN.field(cmd == "-", data, size), size+2485)
        size = Boundary(size, 0).advance(cmd).port
    raw, _ = program(j, 0)
    header = move(HEAD ^ (1 << 11), 13) % (1 << H)
    pin = _retime(header | (raw << H), cuts[0].port, 15*(22*j+10))
    width = cuts[-1].port
    return Row(f"{pin | data << cuts[0].port:0{width}b}", 1-width)


@dataclass(frozen=True)
class Reading:
    counts: tuple[int, ...]
    contacts: tuple[int, ...]


def observe(j: int, ops: tuple[Op, ...], *, backend="auto",
            force: tuple[int, int] | None = None) -> tuple[str, Reading]:
    """Measure the records, independently decoding both counts and taps.

    force=(r,b) starts a separate diagnostic at reload r. Only the later
    records are reported. A nonterminal decrement on zero is illegal.
    """
    cuts = boundaries(j, ops)
    row = initial(j, ops)
    word = int(row.data, 2)
    width = len(row.data)
    probes = [cut.probe(cmd) for cut, cmd in zip(cuts, ops)]
    start = depth = 0
    if force is not None:
        r, bit = force
        if not (0 <= r < len(ops) and isinstance(ops[r], Reload) and bit in (0, 1)):
            raise ValueError("override requires a reload index and a bit")
        depth, ray = probes[r]
        word = (_retime(word, width, depth) & ~(1 << ray)) | (bit << ray)
        start = r+1
    cap = max([j]+[op.base+op.extra for op in ops if isinstance(op, Reload)])+len(ops)
    length = 15*cap+len(END)
    horizon = cuts[-1].spent+length
    launch = _retime(word, width, horizon-depth)
    rewind = Row(f"{launch:0{width}b}", 1-width)
    requests = []
    for cut in cuts[start:]:
        for d in range(1, length+1):
            t = horizon-cut.spent-d
            requests.append((t, t+1-cut.port, 2))
    for d, p in probes[start:]:
        t = horizon-d
        requests.append((t, t-p, 1))
    order = sorted(range(len(requests)), key=requests.__getitem__)
    engine, raw = sample(rewind, (requests[i] for i in order), backend)
    data = dict(zip(order, raw))
    counts = []
    i = 0
    for _ in cuts[start:]:
        trits = "".join("2" if data[r][0] == "1" else data[r][1]
                        for r in range(i, i+length))
        counts.append(_decode(trits, PULSE, (END,))[0])
        i += length
    contacts = tuple(int(data[r]) for r in range(i, len(data)))
    return engine, Reading(tuple(counts), contacts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=0)
    parser.add_argument("--extra", type=int, default=2)
    parser.add_argument("--base", type=int, default=1)
    args = parser.parse_args()
    ops = ("+", "-", Reload(args.extra, args.base), "-", Reload(1, 0), ".")
    engine, live = observe(args.j, ops)
    print(engine, ops)
    print("counts", live.counts, "nonzero", live.contacts)
    for v in (0, 1):
        _, trial = observe(args.j, ops, force=(2, v))
        print("force", v, "after reload", trial.counts)


if __name__ == "__main__":
    main()
