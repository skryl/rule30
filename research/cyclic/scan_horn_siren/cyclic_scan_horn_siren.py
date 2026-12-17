"""Observe every live Siren pop on one stationary Horn orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, VERTICAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import OPS, PERIOD, pack_turn, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RULES = ("1", "01", "", "01")
MARKED = 2
FLAG = "0110"
POP = 7*PERIOD
WRITE = 3*PERIOD
REPORT = 4*PERIOD + ANCHOR
ONE, BOTH, LOW, BADGE, SECOND = range(5)
LINKS = (
    ((10, 3), (4, 20), (8, 25), (5, 30), (8, 10)),
    ((5, 20), (10, 3), (8, 22), (5, 6), (12, 25)),
    ((0, 20), (8, 23), (8, 0), (0, 6), (10, 5)),
    ((5, 21), (10, 23), (0, 3), (0, 12), (8, 23)),
    ((12, 25), (1, 14), (10, 9), (12, 1), (8, 0)),
)
BOOK = {k: (*OPS[j], j == 8) for k, j in
        [(0, 0), (3, 6), (5, 1), (8, 2), (10, 3), (12, 4), (15, 5), (20, 8)]}
BOOK.update({
    1: ((), (0, 0, 2), False), 4: ((), (2, 0, 0), False),
    6: ((0,), (0, 2), False), 9: ((0, 0), (2,), False),
    14: ((2, 0), (0,), False), 21: ((), (0, 2), True),
    22: ((), (2, 0), True), 23: ((0,), (0, 0, 0), True),
    25: ((0, 0), (0, 0), True), 26: ((0, 0, 0), (0,), True),
    30: ((2, 0), (), True),
})


def encode(bits):
    return "".join(b+"000" for b in bits)


def compiled():
    for j, u in enumerate(RULES):
        yield FLAG if j == MARKED else encode(u)
        yield from (FLAG, FLAG, "")


def source(p, b, pops):
    """Direct cyclic-tag execution. Keep all flags, including queued copies."""
    if p < 0 or b not in (0, 1) or pops < 1:
        raise ValueError("expected nonnegative p, bit b and a positive pop count")
    w = encode(str(b)+"1"+"0"*(4*p))
    rules = tuple(compiled())
    for k in range(pops):
        if not w:
            raise AssertionError("the input family stays live")
        push = rules[k % len(rules)] if w[0] == "1" else ""
        yield w, push
        w = w[1:]+push


def key(p, k):
    """Western schedule. It cannot inspect b or the changing source tape."""
    j, d = divmod(k, 4)
    r = j - (4*p+2)
    if d:
        return BADGE if d <= 2 and (r == 3 or r >= 5) else LOW
    if j == 0:
        return ONE
    if j == 1:
        return BOTH
    if r < 0:
        return LOW
    if r in (0, 4):
        return BADGE
    if r == 2:
        return ONE
    return SECOND if r % 2 else LOW


def commands(p, k):
    return 5, 26, 25, 26, 15, *LINKS[key(p, k)][key(p, k+1)]


@lru_cache(maxsize=3)
def west(p, pops, backend):
    if p < 0 or pops < 1:
        raise ValueError("expected nonnegative p and at least one pop")
    y = ""
    for k in reversed(range(pops)):
        for op in reversed(commands(p, k)):
            y = pack_turn(*BOOK[op], y, backend)
    return y


def written(s):
    """The sampled string covers −7 through +7. Occupancy is explicit."""
    if s[12] == "1":
        return ""
    v = s[13] + s[10:12] + s[9]
    return v + (s[7] + s[:3] if s[7] == "1" else "")


@dataclass(frozen=True)
class Report:
    backend: str
    heads: str
    outputs: tuple
    alarms: tuple
    sample_count: int


def replay(p, b, pops, *, cut=None, right="0", backend="auto"):
    """Replay one orbit, optionally suppressing a flag at the live head.

    A cut changes one site before reading the triggering head. The later
    samples follow the ordinary reference run from this point onward.
    """
    if b not in (0, 1):
        raise ValueError("expected b in 0..1")
    if cut is not None and (b != 1 or not 0 <= cut < pops or key(p, cut) != BADGE):
        raise ValueError("cut must select an actual flag-triggering pop")
    y = west(p, pops, backend)
    row = Row(y+packet(b), -len(y), right=right)
    flips = () if cut is None else ((cut*POP, 7),)
    through = POP*(pops-1)+REPORT+len(VERTICAL)
    windows = [(t, SENSOR, 1) for t in range(through)]
    windows.extend((POP*k, 7, 1) for k in range(pops))
    windows.extend((POP*k+WRITE, -7, 15) for k in range(pops))
    windows.extend((n*PERIOD+ANCHOR, START, len(SPATIAL)) for n in range(7*pops-2))
    windows.sort()
    name, values = sample(row, windows, backend, flips=flips)
    column = "".join(v for (_, j, _), v in zip(windows, values) if j == SENSOR)
    hits = tuple(starts(column))
    spatial = tuple(t for (t, j, _), v in zip(windows, values) if j == START and v == SPATIAL)
    raw = {(t, j): v for (t, j, _), v in zip(windows, values) if j in (7, -7)}
    heads, outputs, expected = [], [], []
    for k, ((w, pushed), (u, quiet)) in enumerate(zip(source(p, b, pops), source(p, 0, pops))):
        if cut is not None and k >= cut:
            w, pushed = u, quiet
        head = str(int(raw[POP*k, 7]) ^ 1 ^ int(k == cut))
        s = raw[POP*k+WRITE, -7]
        output = written(s)
        if (head, output) != (w[0], pushed) or (s[9:13] == FLAG) != (pushed == FLAG):
            raise AssertionError((k, head, w, s, output, pushed))
        if "11" in output:
            expected.append(POP*k+REPORT)
        heads.append(head)
        outputs.append(output)
    if hits != tuple(expected) or spatial != hits:
        raise AssertionError((hits, spatial, expected))
    return Report(name, "".join(heads), tuple(outputs), hits, len(column))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--pops", type=int, default=23)
    parser.add_argument("--cut", type=int)
    args = parser.parse_args()
    result = replay(args.p, args.b, args.pops, cut=args.cut)
    print(f"{result.sample_count} sensor samples ({result.backend})")
    for n, push in enumerate(result.outputs):
        if push:
            print(f"Pop {n}, tick {n*POP+WRITE}, wrote {push}")
    print("Alarms", result.alarms)
