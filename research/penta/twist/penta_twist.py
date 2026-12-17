"""Replay the two-input gate, generated tag interactions and stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace

from research.hidden_tile.balance.hidden_tile_balance import CLOCK, MARKER, cutoff, install
from research.general.orbits.orbits import first, sample
from research.penta.lever.penta_lever import follow
from research.penta.slant.penta_slant import LOCATIONS, TABLE, WIDTH, complement, source
from research.general.rule30.rule30 import binary

INITIAL = 0x71B9E2118C3884F7B294351CA53F4
X_MASK = 0x180000000000000000000
Y_MASK = 0xADC00000000000000000000
RAW = (74, 80, 75, 83, 71, 72, 73, 76, 78, 77, 81, 85)
WRITE = (70, 69, 66, 75, 71, 72, 79, 73, 82, 74, 77)
DATES = (20, 29, 39, 40, 46, 65, 66, 72, 73, 74, 76)


def control(x, y):
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected binary inputs")
    return f"0{x}0{1-y}11101000"


def stamp(x, y):
    return INITIAL ^ (X_MASK if x else 0) ^ (Y_MASK if y else 0)


@dataclass(frozen=True)
class Plan:
    x: int
    y: int
    l: str
    r: str
    bits: str
    gap: int

    @property
    def tape(self):
        return control(self.x, self.y) + source(self.l, self.r)

    @property
    def launch(self):
        return 90+1140*len(self.bits)

    @property
    def through(self):
        return cutoff(len(self.bits), len(self.r))

    @property
    def edit(self):
        return 1, self.launch+81

    def build(self):
        base = install(self.bits, len(self.r))
        header = f"{stamp(self.x, self.y):0116b}"[::-1]
        return replace(base, data=base.data[:-234]+header)


def layout(x, y, u, v):
    control(x, y)
    extra = "1"*(len(u)+1)
    l, r = "1111"+12*(binary(u)+extra), 12*(binary(v)+extra)
    gap = (3+len(l)+len(r)+199)//200
    return Plan(x, y, l, r, "0"*gap + l + complement(r), gap)


def prefix(x, y):
    out = list(TABLE.states(control(x, y), 12))[-1][1]
    if out != "0"*(x+1-y)+"1001010":
        raise AssertionError((x, y, out))
    return out


def append_probes(p, windows):
    """Both panel readings, plus the local computation at tick one."""
    j = p.launch
    written = prefix(p.x, p.y)
    packet = written.ljust(9, "0")+str(int(len(written) > 7))+str(int(len(written) > 8))
    windows.extend((0, j+i, b) for i, b in zip(RAW, control(p.x, p.y)))
    windows.append((0, j+80, f"{p.x}0{p.y}"))
    windows.append((1, j+81, written[5]))
    windows.extend((29, j+29+i, b) for i, b in zip(WRITE, packet))
    windows.extend((t, j+98, b) for t, b in zip(DATES, packet))
    return written


def verify(row, observations, *, flip=None):
    observations.sort()
    name, results = sample(row, [(t, i, len(b)) for t, i, b in observations], flip=flip)
    for item, got in zip(observations, results):
        if item[2] != got:
            raise AssertionError((item, got))
    return name


def contacts(p, row):
    windows = []
    first_word = append_probes(p, windows)
    n = len(p.tape)
    history = list(TABLE.states(p.tape, n+5))
    fresh = history[n][1]
    if history[12][1] != p.tape[12:]+first_word or not fresh.startswith(first_word):
        raise AssertionError("control append failed")
    if history[-1][0] != 1 or history[-1][1][0] != first_word[5]:
        raise AssertionError("generated head mismatch")
    end = 34*(n//4)+1
    windows.extend((t, p.launch+t+80, first_word[5]) for t in range(1, end+1, 17))
    t = 77+7140*p.gap
    rebuilt = first_word
    for i, b in enumerate(p.l+p.r, start=3):
        right = i >= len(p.l)+3
        h = p.gap+i-3
        j = p.launch-WIDTH*(h+1)
        q = 4*i
        pointer = q+len(history[q][1])
        raw = p.tape[q:q+4]
        old = history[q][1][4:]
        if history[q][1][:4] != raw or pointer != n+len(rebuilt):
            raise AssertionError(("FIFO address", i))
        added = history[q+4][1][len(old):]
        if history[q+4][1] != old+added or bool(added) != (b == "1"):
            raise AssertionError(("FIFO append", i))
        rebuilt += added
        read = 34*i+(5 if right else 13)
        write = 34*i+(9 if right else 26)
        if not DATES[-1] < read < write < end < t:
            raise AssertionError(("timing", i))
        windows.extend((read, j+read+h0, bit) for h0, bit in zip(LOCATIONS[right], raw))
        for s in (write, t):
            windows.append((s, j+s+(249 if right else 197), added or "000"))
            windows.append((s, j+s+(253 if right else 204), b))
        for s in range(t-9, t+1):
            bit = (CLOCK[s % 17] & 1) ^ int(s == t and first_word[5] == "1")
            windows.append((s, j+WIDTH+s, str(bit)))
        t += 7140+170*int(p.bits[h])
    if rebuilt != fresh:
        raise AssertionError("first generation reconstruction failed")
    return verify(row, windows), history[-1]


@dataclass(frozen=True)
class Trial:
    inputs: tuple[int, int]
    prefix: str
    command: int
    pin: tuple[int, int]
    halts: bool
    first_hit: int | None
    edited_halts: bool
    edited_hit: int | None
    cutoff: int
    backend: str


def replay(x, y, u, v):
    p = layout(x, y, u, v)
    row = p.build()
    backend, (phase, now) = contacts(p, row)
    hit = first(row, MARKER, p.through, site=-12)[1]
    changed = first(row, MARKER, p.through, site=-12, flip=p.edit)[1]
    halts = follow(p.tape)[1]
    edited_halts = follow(complement(now[0])+now[1:], phase)[1]
    for b, result, observed in ((x, halts, hit), (1-x, edited_halts, changed)):
        expected = b != y and u.count("1") < v.count("1")
        predicted = 1224+7140*len(p.bits)+1326*p.bits.count("1") if expected else None
        if result != expected or observed != predicted:
            raise AssertionError((b, y, result, expected, observed, predicted))
    return Trial((x, y), prefix(x, y), len(p.tape)+5, p.edit, halts,
                 hit, edited_halts, changed, p.through, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, choices=(0, 1))
    parser.add_argument("y", type=int, choices=(0, 1))
    parser.add_argument("u")
    parser.add_argument("v")
    args = parser.parse_args()
    print(replay(args.x, args.y, args.u, args.v))
