"""Replay a physical one-cell gate on the two-rule Slant comparison."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import CLOCK, MARKER, cutoff, install
from research.general.orbits.orbits import first, sample
from research.penta.slant.penta_slant import LOCATIONS, TABLE, WIDTH, complement, source
from research.general.rule30.rule30 import binary

PINS = (72, 76, 77, 79, 78, 80, 81, 82)
CONTROL = ("00110000", "01000101")


@dataclass(frozen=True)
class Plan:
    setting: int
    left: str
    right: str
    bits: str
    gap: int

    @property
    def tape(self):
        return CONTROL[self.setting] + source(self.left, self.right)

    @property
    def launch(self):
        return 90 + 1140*len(self.bits)

    @property
    def through(self):
        return cutoff(len(self.bits), len(self.right)-1)

    @property
    def edit(self):
        return 1, self.launch+83

    def build(self):
        base = install(self.bits, len(self.right)-1)
        header = list(WORDS[0]*9)
        for j, char in zip(PINS, CONTROL[self.setting]):
            header[j] = char
        return replace(base, data=base.data[:-234] + "".join(header))


def layout(setting, u, v):
    """Install from the control, the two lengths and individual field bits."""
    if setting not in (0, 1):
        raise ValueError("control must be 0 or 1")
    extra = "1"*len(u)
    l = "11" + 3*(binary(u)+extra)
    r = 3*(binary(v)+extra+"1")
    gap = (2+len(l)+len(r)+199)//200
    return Plan(setting, l, r, "0"*gap + l + complement(r), gap)


def follow(word, phase=0):
    """Observe exact emptiness or a repeated whole tag configuration."""
    seen = set()
    for i, state in enumerate(TABLE.states(word, 40*len(word)+50, phase)):
        if not state[1]:
            return i, True
        if state in seen:
            return i, False
        seen.add(state)
    raise ArithmeticError("sample bound reached")


def check_writes(plan, row):
    """Inspect each raw, written and returning packet on the same trajectory."""
    src = plan.tape
    n = len(src)
    history = list(TABLE.states(src, n))
    phase, generated = history[-1]
    if phase != 0 or history[8][1] != src[8:]+generated[:3]:
        raise AssertionError("bad control write")
    probes = [(0, plan.launch+j, b) for j, b in zip(PINS, src[:8])]
    end = 34*(n//4)+1
    for t in range(1, end+1, 17):
        probes.append((t, plan.launch+82+t, generated[:3]))
    t = 77+7140*plan.gap
    rebuilt = generated[:3]
    for i, b in enumerate(plan.left+plan.right, start=2):
        right = i >= len(plan.left)+2
        h = plan.gap+i-2
        j = plan.launch-WIDTH*(h+1)
        q = 4*i
        pointer = q + len(history[q][1])
        if pointer != n+len(rebuilt) or history[q][1][:4] != src[q:q+4]:
            raise AssertionError(("FIFO address", i))
        old = history[q][1][4:]
        appended = history[q+4][1][len(old):]
        if history[q+4][1] != old+appended or bool(appended) != (b == "1"):
            raise AssertionError(("FIFO write", i))
        rebuilt += appended
        read = 34*i + (5 if right else 13)
        write = 34*i + (9 if right else 26)
        if not 1 < read < write < end < t:
            raise AssertionError(("timing", i))
        for offset, bit in zip(LOCATIONS[right], src[q:q+4]):
            probes.append((read, j+read+offset, bit))
        for s in (write, t):
            probes.append((s, j+s+(249 if right else 197), appended or "000"))
            probes.append((s, j+s+(253 if right else 204), b))
        for s in range(t-9, t+1):
            value = (CLOCK[s % 17] & 1) ^ int(s == t and plan.setting == 0)
            probes.append((s, j+WIDTH+s, str(value)))
        t += 7140+170*int(plan.bits[h])
    if rebuilt != generated:
        raise AssertionError("generated tape mismatch")
    probes.sort()
    backend, results = sample(row, [(t, x, len(b)) for t, x, b in probes])
    for p, got in zip(probes, results):
        if got != p[2]:
            raise AssertionError((p, got))
    return backend, generated


@dataclass(frozen=True)
class Trial:
    command: int
    edit: tuple[int, int]
    written: str
    terminal: int
    drains: bool
    first_hit: int | None
    edited_hit: int | None
    cutoff: int
    backend: str


def replay(setting, u, v):
    p = layout(setting, u, v)
    row = p.build()
    backend, generated = check_writes(p, row)
    q = replace(p, setting=1-setting)
    n = len(p.tape)
    edited = complement(generated[0])+generated[1:]
    if list(TABLE.states(q.tape, n))[-1] != (0, edited):
        raise AssertionError("generated tails differ")
    terminal, drains = follow(p.tape)
    hit = first(row, MARKER, p.through, site=-12)[1]
    changed = first(row, MARKER, p.through, site=-12, flip=p.edit)[1]
    for a, result, found in ((setting, drains, hit), (1-setting, follow(edited)[1], changed)):
        expected = a == 0 and u.count("1") < v.count("1")
        arrival = 1224+7140*len(p.bits)+1326*p.bits.count("1") if expected else None
        if result != expected or found != arrival:
            raise AssertionError((a, result, expected, found, arrival))
    return Trial(n, p.edit, generated[:3], terminal, drains, hit, changed, p.through, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("setting", choices=(0, 1), type=int)
    parser.add_argument("u")
    parser.add_argument("v")
    args = parser.parse_args()
    print(replay(args.setting, args.u, args.v))
