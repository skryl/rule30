"""An adjacent pair hears Bell's shifted clock through a blank interval.

Checks reduced representatives by default. Pass --full for the complete
3,008,512-tick run, starting with the literal nine-bit seed.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.overview.compass_bell import Target, charge
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.pilot.watch_head_pilot import TAIL

OFFSET = (9+110*96-7) % len(TAIL)
SEED = Row(f"{0x18b:09b}"[::-1], 0, "0", TAIL[OFFSET:]+TAIL[:OFFSET])
FOUR = Target(Program(("1", "", "", "")), 1)


def time(p, z, j, word):
    """Master seed age in ticks. The tag table may be fixed (z=0)."""
    if z < 0 or j < 0:
        raise ValueError("negative payload or slot")
    n = (2 if (j+len(binary(word))) % 2 else 22)+26*z
    extra = 0
    for i in reversed(range(len(word))):
        d = charge(p, j+i, word[i])
        n, extra = 64*n+63-d-extra, d+13
    return (n+1) << (5+6*j)


@lru_cache(maxsize=128)
def period(depth, backend="auto"):
    """The proved alternatives are the previous period and twice that period."""
    if depth < 12:
        raise ValueError("need at least twelve guard cells")
    target = "0"*depth+"1"
    t = 416
    for _ in range(depth-11):
        _, (word,) = sample(SEED, [(t, t-depth, depth+1)], backend)
        if word == target:
            return t
        t *= 2
    raise AssertionError("return period exceeded doubling bound")


@dataclass(frozen=True)
class Receipt:
    age: int
    depth: int
    period: int
    pair: tuple[str, ...]
    gates: str
    pulse: bool
    backend: str

    @property
    def heard(self):
        return all(v == "00" for v in self.pair[:-1]) and self.pair[-1] == (
            "01" if self.depth % 2 else "1")


def receive(age, depth=12, *, full=False, backend="auto"):
    """Use two fixed sites throughout the observation starting at age.

    On the final tick even depths require only the right receiver.
    The omitted left receiver is outside the certified strip.
    """
    if age < 0:
        raise ValueError("negative age")
    p = period(depth, backend)
    t = age if full else age % p
    n = depth//2
    x = t-n
    windows = [(t+u, x-1, 2) for u in range(n)]
    windows.append((t+n, x-(depth % 2), 1+(depth % 2)))
    windows.extend(((t+1, t+10, 3), (t+2, t+11, 1)))
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    device, values = sample(SEED, [windows[i] for i in order], backend)
    readings = dict(zip(order, values, strict=True))
    r = Receipt(age, depth, p, tuple(readings[i] for i in range(n+1)),
                readings[n+1], readings[n+2] == "1", device)
    if r.heard != (age % p == 0):
        raise AssertionError((age, depth, r))
    return r


def check(p, z, j, word, depth=12, *, full=False, backend="auto"):
    age = time(p, z, j, word)
    r = receive(age, depth, full=full, backend=backend)
    one = word[:1] == "1"
    active = bool(word) and p.armed(j)
    if r.gates != "1"+str(int(not one))+str(int(not active)) or r.pulse != (one and active):
        raise AssertionError((p, j, word, r))
    if r.heard != (one and active and r.period <= 416 << (6*j)):
        raise AssertionError((p, j, word, r))
    return r


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for j, (_, data) in enumerate(FOUR.program.states("1", 1)):
        print(check(FOUR, 0, j, data, 12+8*j, **vars(args)))
    print("Off-schedule contact on empty input")
    print(receive(time(FOUR, 0, 0, "")+96, **vars(args)))
