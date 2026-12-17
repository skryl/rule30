"""Recover a carry register from the trace of just one moving Rule 30 cell."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cached_property
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def delta(film: str) -> str:
    """Encode each change, discarding the absolute initial polarity."""
    binary(film)
    return "".join("1" if a != b else "0" for a, b in zip(film, film[1:]))


def decode(film: str) -> tuple[str, str]:
    """Return the two raw source columns, ordered from nearest to farthest."""
    e = delta(film)
    p = len(e)//2
    if not p or p % 2 or len(e) != 2*p:
        raise ValueError("need 2p+1 samples with p positive and even")
    a = "".join(str(int(e[t]) & int(e[t+p])) for t in range(p))*2
    if "0" not in a:
        raise ValueError("no clear tick")
    # At a clear tick y=e. Move backwards, toggling through any high run.
    start = a.index("0")
    y = [0]*(2*p)
    for offset in range(2*p):
        t = (start-offset) % (2*p)
        y[t] = int(e[t]) if a[t] == "0" else 1-y[(t+1) % (2*p)]
    if any(y[t] == y[t+p] for t in range(p)):
        raise ValueError("leading column does not complement")
    return "".join(map(str, y)), a


def carry(seed: str, width: int) -> tuple[int, ...]:
    """Rightmost changes at delays 1, 2, 4, ... for a finite patch at 0."""
    if "1" not in binary(seed) or width < 2:
        raise ValueError("need a nonempty live seed and at least two digits")
    # Here the lowest binary place is the rightmost physical cell.
    start = z = int(seed, 2)
    positions = []
    for t in range(1, (1 << (width-1))+1):
        z ^= z << 1 | z << 2
        if not t & (t-1):
            diff = z ^ start
            positions.append(len(seed)-(diff & -diff).bit_length())
    return tuple(positions)


@dataclass(frozen=True)
class Readout:
    seed: str
    width: int

    def __post_init__(self):
        _ = self.rays

    @cached_property
    def rays(self):
        return carry(self.seed, self.width)

    @property
    def j(self):
        return self.rays[-1]

    @property
    def period(self):
        return 1 << self.width

    @cached_property
    def source(self):
        """Reference cycle from ray j to the end of the live seed."""
        z = int(self.seed[::-1], 2)
        z = z << -self.j if self.j <= 0 else z >> self.j
        rows = []
        for _ in range(self.period):
            rows.append(z)
            z ^= z >> 1 | z >> 2
        if z != rows[0]:
            raise AssertionError("source failed to return")
        return tuple(rows)

    def word(self, phase):
        z = self.source[phase % self.period]
        return "".join(str(z >> (r-self.j) & 1) for r in self.rays)

    def encode(self, word):
        """Load one word by lifting its reference phase one bit at a time."""
        if len(binary(word)) != self.width:
            raise ValueError("wrong word length")
        phase = 0
        for k, (b, r) in enumerate(zip(word, self.rays)):
            if self.source[phase] >> (r-self.j) & 1 != int(b):
                phase += 1 << k
        return phase

    @cached_property
    def actions(self):
        return "".join(str(int(bool(z & 3))) for z in self.source)

    def recover(self, film):
        """Match the changes against all rotations of one reference cycle."""
        if len(film) != self.period+1:
            raise ValueError("expected one full cycle and its endpoint")
        phase = (self.actions+self.actions[:-1]).find(delta(film))
        if phase < 0:
            raise ValueError("trace absent from this source")
        return phase, self.word(phase)

    def install(self, word, receiver="00"):
        """Use a common initial receiver immediately to the left of ray j."""
        phase = self.encode(word)
        data = binary(receiver) + f"{self.source[phase]:b}"[::-1]
        return Row(data, self.j-len(receiver))

    def read(self, word, receiver="00", backend="auto"):
        row = self.install(word, receiver)
        windows = [(t, self.j-1+t, 1) for t in range(self.period+1)]
        name, z = sample(row, windows, backend)
        film = "".join(z)
        phase, got = self.recover(film)
        if word != got:
            raise AssertionError((word, got))
        y, a = decode(film)
        for t, (u, v) in enumerate(zip(y, a)):
            if int(u)+2*int(v) != self.source[(phase+t) % self.period] & 3:
                raise AssertionError("incorrect two-column decoding")
        return name, phase, film

    def visits(self, start=0, backend="auto", *, diagnostic=False):
        """Replay one cycle of ordinary gates. Test flips on separate runs."""
        if start < 0:
            raise ValueError("negative start")
        j, p = self.j, self.period//2
        row = Row(self.seed)
        windows = [(t, j+t-2, 5) for t in range(start, start+3*p+2)]
        name, raw = sample(row, windows, backend)
        film = "".join(w[1] for w in raw[:2*p+1])
        if self.recover(film) != (start % self.period, self.word(start)):
            raise AssertionError("source phase mismatch")
        open_at = [i for i, w in enumerate(raw) if w[2] == "0"]
        events = []
        for i, k in zip(open_at, open_at[1:]):
            if i >= 2*p:
                break
            w, z, _, a, b = map(int, raw[i])
            gap = k-i-1
            new_z, new_w = z ^ a, w ^ z
            wait = gap & 1
            if not (0 <= gap <= p and (gap == 0) == (a == b == 0)
                    and raw[i+1][:2] == f"{new_w}{new_z}"
                    and raw[k][:2] == f"{new_w ^ wait}{new_z ^ wait}"
                    and int(raw[k+1][0]) == (new_w ^ new_z)):
                raise AssertionError(("visit", i, gap))
            t, u = start+i, start+k
            if diagnostic:
                _, edited = sample(row, windows[i+1:k+2], backend, flip=(t+1, j-1+t+1))
                if (any(h[2:] != s[2:] for h, s in zip(edited, raw[i+1:]))
                        or any(h[0] != s[0] for h, s in zip(edited[:-1], raw[i+1:]))
                        or edited[-1][0] == raw[k+1][0]):
                    raise AssertionError("incorrect response to a separate one-cell change")
            events.append((t, f"{a}{b}", z, new_z, u, int(raw[k+1][0])))
        if len(events) != p:
            raise AssertionError("missing visit")
        return name, events


def rotate(slots, code):
    """The two consecutive raw W observations. Code is (A, gap parity)."""
    a, b = map(int, code)
    return str(int(slots[1]) ^ b) + str(int(slots[0]) ^ a)


def pairs(trace):
    """All triples of consecutive visits on one 5-cell moving window."""
    visits = [i for i, cells in enumerate(trace[:-1]) if cells[2] == "0"]
    prev = None
    for i, k in zip(visits, visits[1:]):
        gap = k-i-1
        code = trace[i][3]+str(gap % 2)
        incoming = trace[i][0]+trace[i+1][0]
        outgoing = trace[k][0]+trace[k+1][0]
        if outgoing != rotate(incoming, code):
            raise AssertionError("masked exchange mismatch")
        if prev is not None:
            t, initial, first, delay = prev
            if first == code == "10":
                raise AssertionError("forbidden pair")
            yield t, initial, first, code, delay, gap, outgoing
        prev = i, incoming, code, gap


def crossing(backend="auto"):
    """One native orbit, with 32 consecutive addresses at the crossing."""
    distance = 196608
    start = distance//2
    end = (distance+31+6144)//2
    queries = [(t, t-distance-31, 36) for t in range(start, end+1)]
    name, raw = sample(Row("1"), queries, backend)
    expected = set(product(("00", "01", "10", "11"), repeat=3))
    expected = {e for e in expected if e[1:] != ("10", "10")}
    lag = {"00": 0, "01": 1, "10": 2, "11": 1}
    last = 0
    for d in range(32):
        seen = set()
        trace = [w[31-d:36-d] for w in raw]
        for t, value, a, b, g, h, _ in pairs(trace):
            offset = 2*t-d
            if (0 <= offset <= 6144-16 and (g, h) == (lag[a], lag[b])
                    and (value, a, b) not in seen):
                last = max(last, offset+16)
                seen.add((value, a, b))
        if seen != expected:
            raise AssertionError((d, expected-seen))
    return name, 32*len(expected), last


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10110", help="low carry first")
    parser.add_argument("--seed", default="1")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--crossing", action="store_true")
    parser.add_argument("--backend", default="auto", choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    board = Readout(args.seed, len(args.word))
    which, index, trace = board.read(args.word, backend=args.backend)
    print(which, "carry positions", board.rays, "receiver", board.j-1)
    print("Prepared receiver", trace)
    print("Recovered phase and word", *board.recover(trace))
    _, visits = board.visits(args.start, args.backend, diagnostic=args.diagnostic)
    print("Original orbit")
    print("tick AB Z Z' next W_after_next")
    for visit in visits:
        print(*visit)
    if args.diagnostic:
        print("Separate one-cell comparisons", len(visits))
    if args.crossing:
        print("Crossing backend, cases and required width", *crossing(args.backend))
