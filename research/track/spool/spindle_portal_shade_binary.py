"""A quotient bank driven by independent 713-site Rule 30 records.

Only the layout and the sampling horizon are computed before the orbit.
The rank trits, moving probes and rank states are read from that one orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal import controller
from research.track.spool.spindle_portal_shade import CLOCK, PLATE, _trit


@lru_cache(maxsize=16)
def rank(k: int) -> int:
    """First set bit after 2**k pulses, starting from a blank prefix."""
    if k < 0:
        raise ValueError("expected a nonnegative rank")
    width = 32
    while True:
        x, mask = 0, (1 << width)-1
        for _ in range(1 << k):
            for c in CLOCK:
                x ^= ((x << 1) | (x << 2) | int(c != "0") | 2*int(c == "2")) & mask
        if x:
            return (x & -x).bit_length()-1
        width *= 2


@lru_cache(maxsize=16)
def wall(k: int) -> str:
    """Expected cyclic trits from the temporal transfer at successive rays."""
    words = CLOCK*(1 << k)
    for _ in range(rank(k)):
        value = False
        stream = []
        for c in words:
            stream.append("2" if value else str(int(c == "2")))
            value ^= c != "0"
        words = "".join(stream)
    return words


@lru_cache(maxsize=2)
def record(bit: str) -> str:
    # The Restart spelling "0" denotes PLUS (add one on a low marker).
    p = controller("0" if bit == "1" else "1")
    return f"{p.word >> 19:0713b}"


@dataclass(frozen=True)
class Layout:
    count: int
    limit: int
    fixed: str
    west: str

    @property
    def port(self) -> int:
        return 111+713*self.count

    @property
    def origin(self) -> int:
        return 64+495*self.count

    def row(self, data: str, selector: int) -> Row:
        if len(data) != self.count or set(data)-set("01") or selector not in (0, 1):
            raise ValueError("expected one bit per record and a binary selector")
        s = self.west+"".join(record(c) for c in reversed(data))+self.fixed+f"{int(selector)}00"
        return Row(s, 1-len(s), "0", "0")


@lru_cache(maxsize=8)
def layout(count: int, limit: int) -> Layout:
    if count < 0 or limit < 1:
        raise ValueError("expected nonnegative count and positive rank limit")
    p = controller("")
    fixed = f"{p.word:019b}"
    p.append(0, 0, PULSE*(33*count))
    p.append(PLATE[0], 89, CLOCK[::-1]*4)
    length = rank(limit)+1
    p.append(0, length, "")
    return Layout(count, limit, fixed, f"{p.word >> 19:0{89+length}b}")


@dataclass(frozen=True)
class Trace:
    k: int
    ray: int
    offset: int
    trits: str
    loaded: str
    signs: str
    neighbors: str
    before: str
    after: str

    @property
    def period(self):
        return 15 << self.k


def replay(q: Layout, data: str, selector: int = 0, backend="auto",
           *, edit=None) -> tuple[str, list[Trace]]:
    """Sample a common horizon, including unpromised post-terminal ticks.

    Only entries m satisfying 2**k * m <= the actual tally are certified.
    No inferred tally is used to set the horizon or generate a query.
    """
    change = None
    if edit is not None:
        what, k, m = edit
        if what not in ("memory", "trigger") or not (1 <= k <= q.limit and 0 <= m << k <= q.count):
            raise ValueError("expected (memory or trigger, rank, visit)")
        j = rank(k)
        gap = (j-1)//2
        tick = q.origin+(15 << k)*m
        if what == "trigger":
            tick += gap+2
            j = 2*gap
        change = tick, tick-q.port-j
    d = rank(q.limit)+1
    stop = q.origin+15*q.count+(d-1)//2+4
    windows = [(t, t-q.port-d, d+3) for t in range(q.origin, stop)]
    engine, run = sample(q.row(data, selector), windows, backend, flip=change)
    ordered = [s[::-1] for s in run]  # ray j occupies position j+2
    out = []
    for k in range(1, q.limit+1):
        j = rank(k)
        gap = (j-1)//2
        period = 15 << k
        cut = "".join(_trit(s[j:j+2][::-1]) for s in ordered)
        visits = range(0, 15*q.count+1, period)
        signs = "".join(str(int(ordered[t+gap+2][2*gap+2]) ^ (gap % 2)) for t in visits)
        loaded = "".join(ordered[t][j+2] for t in visits)
        neighbors = "".join(ordered[t+gap+2][2*gap+3] for t in visits)
        before = "".join(ordered[t+gap+2][2*gap+4] for t in visits)
        after = "".join(ordered[t+gap+3][2*gap+4] for t in visits)
        out.append(Trace(k, j, gap+2, cut, loaded, signs, neighbors, before, after))
    return engine, out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="101011011101")
    parser.add_argument("--limit", type=int, default=4)
    parser.add_argument("--selector", choices=(0, 1), type=int, default=0)
    args = parser.parse_args()
    q = layout(len(args.data), args.limit)
    engine, traces = replay(q, args.data, args.selector)
    i = args.data.count(str(1-args.selector))
    print(f"{engine} at {q.origin}, {q.port+rank(q.limit)+1} initial sites")
    print(f"tally {i}, showing only samples within the certified intervals")
    print("rank  distance  ticks  offset  complete  written   aligned end   cell changes")
    for t in traces:
        m = i >> t.k
        print(f"{t.k:4}  {t.ray:8}  {t.period:5}  {t.offset:6}  {m:8}  "
              f"{t.loaded[:m+1]:8}  {t.signs[:m+1]:12}  "
              +" ".join(f"{x}→{y}" for x, y in zip(t.before[:m+1], t.after[:m+1])))


if __name__ == "__main__":
    main()
