"""Recurring Rule 30 pulse writes on a literal input and a period-67 west."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_five.compass_bell_crest_five import cells
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


PACKET = 282
WIDTH = 9
PERIOD = 67


def tick8(x):
    for _ in range(8):
        x ^= (x >> 1) | (x >> 2)
    return x


@lru_cache(maxsize=1)
def stock():
    x = v = PACKET
    for _ in range(115-WIDTH):
        x <<= 1
        x |= (tick8(x) ^ (x >> WIDTH)) & 1
        x %= 1 << 16
        v = 2*v+(x & 1)
    w = cells(115, v)
    if w[:48] != w[PERIOD:]:
        raise AssertionError("unexpected western seam")
    return w[-PERIOD:][::-1]


def install(word):
    return Row(binary(word), 0, stock(), "0")


def choose(a, b, c, d, e, f):
    if a:
        return int(not (b and ((c != d) or (c and d and not e and not f))))
    return int(not (not b and not c and d))


def use_mask(window):
    """Toggle one data site at a time, then run its exact eight-tick cone."""
    x = int(window[::-1], 2)
    v = (tick8(x) >> 1) & 1
    return sum(1 << i for i in (2, 3, 4)
               if v != (tick8(x ^ (1 << (WIDTH+i))) >> 1) & 1)


def check(window):
    if window[:WIDTH] != cells(WIDTH, PACKET) or window[WIDTH] != "0":
        raise AssertionError(("missing packet or guard", window))
    a, *rest = map(int, window[WIDTH+1:WIDTH+7])
    expected = choose(a, *rest)
    normal = use_mask(window)
    alternate = use_mask(window[:WIDTH+1]+str(1-a)+window[WIDTH+2:])
    if normal == alternate:
        raise AssertionError(("unchanged effective tests", window))
    return a, expected, normal, normal & ~alternate


@dataclass(frozen=True)
class Result:
    backend: str
    rounds: int
    ones: int
    active: int
    vetoes: int
    first: str
    pulse: int | None


def replay(word, rounds, backend="auto", pulse=None):
    """Use round zero for the first completed eight-tick warmup."""
    if rounds <= 0 or (pulse is not None and not 0 <= pulse < rounds):
        raise ValueError("invalid round count or diagnostic pulse")
    row = install(word)
    probes = []
    for m in range(1, rounds+1):
        probes.append((8*m, -m-WIDTH, 18))
        probes.append((8*m+7, -m-2, 3))
    probes.append((8*(rounds+1), -rounds, 1))
    name, raw = sample(row, probes, backend)
    states, active, veto = [], [], []
    for n in range(rounds):
        a, out, mask, lost = check(raw[2*n])
        states.append(str(a))
        active.append(bool(mask))
        veto.append(bool(lost))
        observed = raw[2*n+2][WIDTH+1] if n+1 < rounds else raw[-1]
        if raw[2*n+1] != f"1{1-out}1" or observed != str(out):
            raise AssertionError(("incorrect pulse", n))
        if n >= 2 and not any(active[-3:]):
            raise AssertionError(("three inactive rounds", n))
        if n >= 3 and not any(veto[-4:]):
            raise AssertionError(("four rounds without a suppressible read", n))
    if pulse is not None:
        diagnostic(row, pulse, backend)
    return Result(name, rounds, states.count("1"), sum(active), sum(veto),
                  "".join(states[:64]), pulse)


def diagnostic(row, n, backend):
    m = n+1
    t, j = 8*m+8, -m-1
    change = (t-1, j)
    observed = []
    for edits in ([], [change]):
        window = [(t, j-WIDTH, 18), (t+8, j, 1)]
        _, (head, result) = sample(row, window, backend, flips=edits)
        sensitivity = []
        for i in (2, 3, 4):
            _, (value,) = sample(row, [window[-1]], backend, flips=edits+[(t, j+i)])
            sensitivity.append(value != result)
        observed.append((head, sensitivity))
    (a, p), (b, q) = observed
    changed = [i-WIDTH for i in range(len(a)) if a[i] != b[i]]
    if changed != [1] or p == q:
        raise AssertionError(("ineffective diagnostic pulse", n, changed, p, q))
    return p, q


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="")
    parser.add_argument("--rounds", type=int, default=1000)
    parser.add_argument("--pulse", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, args.rounds, args.backend, args.pulse))
