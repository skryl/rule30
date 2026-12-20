"""A programmable counter with a live parity digit in Rule 30.

+ and - move one unit, . holds, ~ toggles the low bit. E and O add
two if even or odd. Lowercase e and o subtract two under the same
condition. Programs must not attempt to subtract more than present.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import ADAPTER, MINUS, PULSE, _Compiler
from research.bobbin.relay.bobbin_relay_rail_twin_stage import _prepare
from research.general.grid_revisit import grid_revisit_clock_rail as rail
from research.general.grid_revisit.grid_revisit_clock_rail_counter import cap
from research.general.grid_revisit.grid_revisit_clock_rail_restart import FORK, Layout
from research.general.orbits.orbits import EXE, ports, sample
from research.general.rule30.rule30 import Row

# Same 905-ray literals as Op.bits in Rule30/GridRevisitClockRailParity.lean.
WORDS = {
    "+": int(  # inc
        "18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e501eaecf203d6d9e407abb3c80f56d9"
        "e407ae1f293d5d9e501eaecf24d845c7fca7696234d6d2c469bfa633bf1feb87cbddbee1dfc2c35d"
        "a135b4b00ef13d5c3e501eb87ca4f5767901eba9bc18525c760c2a2e3c18525c760", 16),
    "-": int(  # dec
        "18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8ff94ed2c469ada588d35fd2c4"
        "69b68f767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eaecf203d6d9"
        "e501eba9bc18525c760c2a2e3c1854971e0c2a2e3c1854971e0c2a2e3c18525c760", 16),
    ".": int(  # hold
        "18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e407ae1f293d5b679407ae1f280f56d9"
        "e501eba9bc18545c760c28bc88d35fd31026b696234dfd2cb0c80f5b67901eb87ca4f5767926c22e"
        "3c185261dfc2a2e3c18586bb426b696204d6d2c469afe9633bf1feb87cbddbee1df", 16),
    "~": int(  # toggle
        "18586bb426b696234dfd31026bfa58a34d7f4b2c3203d6d9e407ae1f293d40c45f0a8b8ec1854987"
        "7f0a92e3bf8586bb426b696234d7f4b11a6fe98a34d7f4b11a6fe98813532899f293d5d9e407ae1f"
        "293d40c45f0a8b8ec18549877f0a8b8ec1854971a81bfa633bf1feb87cbddbee1df", 16),
    "O": int(  # raiseOdd
        "18586bb426b69601de27abb3c80f5c3e527ab6cf280f56e20b00a4c3b061525c7830a4c3b0614971"
        "e0c292e3b06149877f0a8b8f061525c7830a2f2234db47bb3c80f5767901eb87cbddbee1dfc2c35d"
        "a135b4b00ef13d5c3e501eb87ca4f5767901eba9bc18525c760c2a2e3c18525c760", 16),
    "E": int(  # raiseEven
        "18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8ff94ed2c0"
        "3bc4f5767949eaecf203d6d9e407ae1f280f56d9e501eba9bc18525c6a06fe98a34d7f4b19df8ff5"
        "c3e527abb3c80f5c3e501eba9bc18525c7830a4b8ec185261dfc2a2e3c18525c760", 16),
    "o": int(  # lowerOdd
        "18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8efe15171d"
        "830a8b8efe15171d830a8b8efe15171d830a8b8ff94ed2c03bc4f5767949eaecf203d6e20b00a4c3"
        "b06149877f0a8b8ff94ed2c469b68f767901eadb3ca4f5767901eadb3cbddbee1df", 16),
    "e": int(  # lowerEven
        "18586bb426b69601de27abb3c9361171e0c292e3bf8545c7830a4b8ff94ed2c469ada588d35fd2c4"
        "69b68f767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eaecf203d6d9"
        "e501eba9bc18525c760c2a2e3c1854971e0c2a2e3c1854971e0c2a2e3c18525c760", 16),
}


@lru_cache(maxsize=8)
def literal(op):
    """One raw tick-zero record in increasing physical site order."""
    return f"{_prepare(PULSE[:4], WORDS[op], 905):0905b}"


def _data(program, a):
    if a not in (0, 1) or set(program)-WORDS.keys():
        raise ValueError("expected one input bit and instructions over +-.~OEoe")
    head = f"{ADAPTER[0]<<3 | int(a)<<2:022b}"
    return "".join(literal(x) for x in reversed(program))+head


def initial(program, a, period="."):
    """A finite instruction prefix followed by a repeating command stream."""
    if not period or set(period)-WORDS.keys():
        raise ValueError("expected a nonempty command period")
    data = _data(program, a)
    return Row(data, 1-len(data), "".join(literal(x)[::-1] for x in period), "0")


@dataclass(frozen=True)
class Reading:
    position: int
    tick: int
    site: int
    upper: int
    even: int

    @property
    def number(self):
        return 2*self.upper+1-self.even


def observe(row, count, *, backend="auto", s=0):
    """Measure through count commands using the actual first missing highs."""
    if count < 0:
        raise ValueError("expected a nonnegative number of commands")
    requests = []
    for j in range(count+1):
        for k in range(j+1):
            t = 4+645*j+15*k
            x = s+t-(22+905*j)+1
            requests.extend(((t, x, 1), (t+5, x+6, 1)))
    order = sorted(range(len(requests)), key=requests.__getitem__)
    engine, words = sample(row, (requests[i] for i in order), backend)
    raw = dict(zip(order, words))
    readings = []
    for j in range(count+1):
        for k in range(j+1):
            i = j*(j+1)+2*k
            if raw[i] == "0":
                t, x, _ = requests[i]
                readings.append(Reading(j, t, x, k, int(raw[i+1])))
                break
        else:
            raise ValueError(f"missing marker after command {j}, check for underflow")
    return engine, tuple(readings)


def layout(size, e=19):
    if min(size, e) < 0:
        raise ValueError("expected nonnegative dimensions")
    d = 4+645*(size+1)
    b = (d+119)//120
    n = 33+905*(size+1)+713*b
    c = 33*b+e
    return Layout(n, d, b, c, c+36, n+203*c+7847-d, d+510*c+17588)


@lru_cache(maxsize=6)
def _endpoint(size):
    """The entire terminal after the last 905-ray word depends on size alone."""
    g = layout(size)
    cpu = _Compiler()
    cpu.append(0, 0, PULSE*(43*(size+1))+PULSE[:4])
    cpu.append(FORK, 11, "")
    for _ in range(g.buffer):
        cpu.append(MINUS, 713, "")
    return f"{cpu.word:0{cpu.width}b}"


def install(program, a, e=19):
    """Add an all-time zero detector. O makes even the input one count as positive."""
    g = layout(len(program), e)
    records = _data(program+"O", a)
    gap = (f"{rail.phases()[11]:0713b}"*g.k)[1:]
    row = Row(cap(g.r)+gap+_endpoint(len(program))+records, -1160-4*g.r, "01", "0")
    if row.start+len(row.data) != g.s+1:
        raise AssertionError("misaligned terminal")
    return g, row


def test_zero(program, a, *, backend="auto", e=19):
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying the stationary test")
    g, row = install(program, a, e)
    return ports(row, rail.MARKER, g.r+232, 218, backend, site=-773)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="instructions over +-.~OEoe")
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("--alarm", action="store_true", help="attach and scan the stationary detector")
    args = parser.parse_args()
    if args.alarm:
        print(test_zero(args.program, args.a))
    else:
        name, states = observe(initial(args.program, args.a), len(args.program))
        print("step    tick    site   pairs  even   N")
        for r in states:
            print(f"{r.position:4} {r.tick:7} {r.site:7} {r.upper:7} {r.even:5} {r.number:3}")
        print(name)
