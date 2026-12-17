"""Align different Queue durations at a shared absolute sampling site.

The small program (1, empty) is replayed with ordinary Rule 30 rows.
The two-pass Cascade examples check source states and schedules only.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import encode, layout
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary

LATE = Program(("1", ""))
CASCADE = Program(("100", "1", ""))


@dataclass(frozen=True)
class Station:
    pin: int
    flight: int


def station(program, n, k):
    if n < 0 or k < 0:
        raise ValueError("negative length or index")
    width = max(2, max(map(len, program.rules)))
    period = 1 << max(1, sum(map(len, program.rules)))
    bound = period << (3*k+3*(n+width*k))
    return Station(159+104*bound, 315+208*bound)


@dataclass(frozen=True)
class Small:
    row: Row
    opening: int
    site: Station


def small(word):
    if not binary(word) or len(word) > 2:
        raise ValueError("use a one- or two-bit word")
    site = station(LATE, len(word), 1)
    g = layout(LATE, word[:1], word[1:])
    x = encode(LATE, word[:1], word[1:])
    shift = site.pin-g.plan.pin
    return Small(Row(x.data, x.start+shift, x.left, x.right), g.plan.opening, site)


def contacts(words, backend="auto"):
    """Sample every cell possibly affected by any of these finite patches."""
    cases = [small(w) for w in words]
    if not cases or any(x.site != cases[0].site for x in cases):
        raise ValueError("supply words of one common length")
    left = min(x.row.start-x.opening for x in cases)-143
    end = max(x.row.start+len(x.row.data)+x.opening for x in cases)
    pin = cases[0].site.pin
    bands = []
    for word, x in zip(words, cases, strict=True):
        _, (data,) = sample(x.row, [(x.opening, left, end-left)], backend)
        phase, remaining = list(LATE.states(word, 1))[-1]
        if phase != 1 or 2*(launch(3, remaining)-launch(0, word)) != x.opening:
            raise AssertionError("incorrect natural launch")
        bits = int(data[::-1], 2)
        live = remaining.startswith("1")
        if (bits >> (pin-left) & 1) == live:
            raise AssertionError("the late program uses negative polarity")
        bands.append(bits ^ (int(live) << (pin-left)))
    if len(set(bands)) != 1:
        raise AssertionError("the aligned rows differ away from the selected tap")
    return pin, tuple(x.opening for x in cases)


def overlap(backend="auto"):
    """The run of 10 reaches the initial row for 00 after 764 ticks."""
    a, b = small("00"), small("10")
    t = b.opening-a.opening
    left = min(a.row.start, b.row.start-t)-143
    stop = max(a.row.start+len(a.row.data), b.row.start+len(b.row.data)+t)
    _, (value,) = sample(b.row, [(t, left, stop-left)], backend)
    if value != cone(a.row, left, stop):
        raise AssertionError("distinct prefixes before the collision")
    return t


def replay(word, *, diagnostic=False, backend="auto"):
    if word not in ("0", "1"):
        raise ValueError("use a single bit for the full alarm replay")
    x = small(word)
    flip = (x.opening, x.site.pin) if diagnostic else None
    expected = x.opening+x.site.flight
    mode, data = sample(x.row, ((t, -2, 4) for t in range(expected+1)), backend, flip=flip)
    first = data.index("0011") if "0011" in data else None
    if first != (expected if (word == "1") ^ diagnostic else None):
        raise AssertionError("incorrect stationary alarm")
    return mode, word, x.opening, x.site.pin, diagnostic, first


def admitted(w):
    v = binary(w)[3:]
    return (len(w) % 3 == 0 and w.startswith("1") and w[2] == "0"
            and "1" not in v[1::3]+v[2::3] and v[::3].count("1") >= 2)


@dataclass(frozen=True)
class Schedule:
    index: int
    elapsed: int
    word: str
    tape: str
    site: Station


def schedule(u, b):
    n = binary(u).count("1")
    if n < 2 or b not in (0, 1):
        raise ValueError("use a binary selector and at least two active blocks")
    w = f"1{int(b)}0"+"".join(c+"00" for c in u)
    k = len(w)+3*n+11
    tape = "1"*(n+2) if b else "0"+"100"*(n+1)
    age = launch(3*k, tape)-launch(0, w)
    return Schedule(k, 16*age, w, tape, station(CASCADE, len(w), k))


def verify(u, b):
    """Check the two source passes and the actual command durations."""
    q = schedule(u, b)
    states = list(CASCADE.states(q.word, q.index))
    if len(states) != q.index+1 or states[-1] != (2, q.tape):
        raise AssertionError("incorrect generated word")
    if any(i == 2 and t.startswith("1") for i, t in states[:-1]):
        raise AssertionError("earlier mark")
    previous = -1
    for j, (_, v) in enumerate(states):
        age = 16*(launch(3*j, v)-launch(0, q.word))
        if age <= previous:
            raise AssertionError("nonpositive duration")
        previous = age
    if previous != q.elapsed:
        raise AssertionError("incorrect schedule")
    for i in range(u.count("1")):
        phase, v = states[len(q.word)+3*i+(4 if b else 3)]
        if not v.startswith("1") or CASCADE.rules[phase] != ("1" if b else "100"):
            raise AssertionError("second-pass write missing")
    return q


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suffix", nargs="?", default="11")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flight", action="store_true")
    args = parser.parse_args()
    print("Generated at", contacts(("0", "1"), args.backend))
    print("Collision at", contacts(("00", "10", "01", "11"), args.backend))
    print("Earlier overlap at", overlap(args.backend))
    for bit in range(2):
        print("Schedule only", verify(args.suffix, bit), flush=True)
    if args.flight:
        for edit in (False, True):
            for bit in ("0", "1"):
                print(replay(bit, diagnostic=edit, backend=args.backend), flush=True)
