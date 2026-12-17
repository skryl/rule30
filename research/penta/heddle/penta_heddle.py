"""Two causal sweeps and an all-tick Flare verdict on the word (b,!b)^n.

Only n and the launch bit b enter the installation. A separate interpreter
checks all command and write contacts and the ensuing stationary verdict.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.flare.pin.flare_pin import KEY, place, prepare
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row

TABLE = Program(("00", "11"))


def duration(n):
    return 24*n


def launch(n):
    return place(duration(n)) + duration(n)


def due(n):
    return duration(n)+2*place(duration(n))-3


@lru_cache(maxsize=16)
def common(n):
    if n < 1:
        raise ValueError("use a positive number of input pairs")
    t = duration(n)
    # Pin's upper suffix starts at launch minus 2t.
    x = prepare(3 << (2*t-3), t)
    if x.start + len(x.data) != launch(n)-1:
        raise AssertionError("bad placement")
    return x


def install(n, b):
    if b not in (0, 1):
        raise ValueError("binary input required")
    x = common(n)
    return Row(x.data + "0" + str(int(b)), x.start, x.left)


def head(n, k):
    return 6*k + int(k >= 2*n or k % 2 == 1)


def key(k, j):
    return 6*k+2+2*j


def point(n, t):
    return t, launch(n)-t


def alarm(x, n, edit=None, backend="auto"):
    return first(x, "00", due(n), backend, site=2, vertical=True, flip=edit)[1]


@dataclass(frozen=True)
class Report:
    launch: int
    heads: str
    generated: str
    masks: tuple
    second: str
    last: tuple
    through: int
    alarm: int | None
    reversed: int | None


def replay(n, b, backend="auto"):
    x = install(n, b)
    t = duration(n)
    windows = [(*point(n, i), 1) for i in range(t+1)]
    windows += [(t, place(t)-9, 10)]
    name, raw = sample(x, windows, backend)
    if raw.pop() != KEY + str(b):
        raise AssertionError("incorrect receiver aperture")
    if not all(int(v) == (b ^ (i % 2)) for i, v in enumerate(raw)):
        raise AssertionError("lost phase")
    word = (str(b) + str(1-b))*n
    states = list(TABLE.states(word, 4*n))
    heads, generated, masks = "", "", []
    for k, (phase, tape) in enumerate(states[:-1]):
        value = raw[head(n, k)]
        if value != tape[0]:
            raise AssertionError(("pop", k, tape, value))
        heads += value
        if value == "1":
            for j, d in enumerate(TABLE.rules[phase]):
                when = key(k, j)
                m = k + len(tape) + j
                masks.append((k, j, m, raw[when]))
                if k < 2*n:
                    if m != 2*n + len(generated) or raw[head(n, m)] != d:
                        raise AssertionError(("wrong return", k, j, m))
                    if head(n, m) != 6*m + (int(d) ^ int(raw[when])):
                        raise AssertionError("incorrect phase offset")
                    generated += d
    if len(states) != 4*n+1 or generated != states[2*n][1]:
        raise AssertionError("incomplete sweeps")
    second = states[-1][1]
    if second != ("" if b else "0011"*n):
        raise AssertionError("incorrect feedback")
    last = point(n, head(n, 4*n-1))
    high = alarm(x, n, backend=name)
    reverse = alarm(x, n, last, name)
    if (high, reverse) != ((due(n), None) if not second else (None, due(n))):
        raise AssertionError(("incorrect alarm", high, reverse))
    return Report(launch(n), heads, generated, tuple(masks), second, last,
                  due(n), high, reverse)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pairs", type=int, nargs="?", default=4)
    args = ap.parse_args()
    if args.pairs <= 0:
        ap.error("use at least one pair")
    for b in (0, 1):
        x = replay(args.pairs, b)
        print("bit", b, "at", x.launch, "heads", x.heads,
              "generated", x.generated, "after two sweeps", x.second or "empty")
        print(" last head", x.last, "first 00 through", x.through,
              "ordinary", x.alarm, "edited", x.reversed)


if __name__ == "__main__":
    main()
