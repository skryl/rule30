"""Replay a generated second opportunity on the autonomous site-3 clock."""
from argparse import ArgumentParser

from research.compass_queue.flare_retry.compass_queue_flare_retry import tap
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.free.quick_stop_free import EARLY, install, verify
from research.quick_stop.queue.quick_stop_queue import Command, Result
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(("", "10"))
STRIP = 0x386A8E1A5A8E
DATES = {
    "": None, "0": None, "1": 307,
    "00": None, "01": 1616, "10": 648, "11": 890,
    "000": None, "001": 307, "010": None, "011": 912,
    "100": 362, "101": 494, "110": 307, "111": 307,
}
CHANGES = {
    "01": {"writer": (4, 83), "child": (204, 280), "initial": (0, 79)},
    "11": {"initial": (0, 82)},
    "001": {"marked": (20, 96)},
    "011": {"initial": (0, 76), "late": (780, 856)},
}


def age(k, word):
    """Radix-four command age, with k whole commands behind us."""
    if k < 0:
        raise ValueError("negative command count")
    value = 1 + sum((int(b)+1) << (2*i) for i, b in enumerate(binary(word)))
    return value << (2*k)


def third(a, b):
    return (25 if b else 21) if a else 27


def bits(word):
    """The raw tape. Two length flags select fixed masks."""
    n = len(binary(word))
    if n > 3:
        raise ValueError("expected a tape of length at most three")
    a, b, c = map(int, word.ljust(3, "0"))
    z = 0x1C1768EC78 | a << 33 | b << 30
    if n < 2:
        z ^= 0x20000
    if n % 2:
        z ^= 0x84433
    if n == 3:
        z ^= (a ^ c) << third(a, b)
    return z


def encode(word):
    return install(STRIP | bits(word) << 48)


def decode(x):
    a, b = x[82], x[79]
    if x[66]:
        return str(a) if x[49] else ""
    return f"{a}{b}" + (str(x[49+third(a, b)]) if x[49] else "")


def commands(word):
    """Through the first mark, exhaustion or two productive writes."""
    z = bits(word)
    if (evolve(z, 2) ^ z) >> 35 or evolve(z, 1) >> 36 != 1:
        raise AssertionError("wrong raw program")
    path = []
    for i, (phase, w) in enumerate(PROGRAM.states(word, 3)):
        tick = 2*(age(i, w)-age(0, word))
        index = tap(z, 2*i)
        if w and index < 0:
            raise AssertionError("tap outside the certified header")
        site = 49+index+tick if w else None
        marked = phase == 0 and w.startswith("1")
        path.append(Command(phase, w, tick, site, marked))
        if marked or not w:
            break
    return tuple(path)


def _conflicts(x, word, t, flip, backend):
    """Three conflicting moving-frame samples exclude every marked parse."""
    z = bits(word)
    checks = [(33, 1), (27, 48-age(0, word)), (25, 64-age(0, word))]
    windows = [(t, 49+i+t, 1) for i, _ in checks]
    _, rows = sample(x, windows, backend, flip=flip)
    for (u, p, _), (i, n), bit in zip(windows, checks, rows, strict=True):
        actual = int(bit) ^ int((u, p) == flip)
        assert actual != (evolve(z, 2*n) >> i & 1)


def replay(word, *, edit=None, cycles=160, backend="auto"):
    x = encode(word)
    path = commands(word)
    assert decode(x) == word
    if edit is not None and edit not in CHANGES.get(word, {}):
        raise ValueError("edit unavailable on this tape")
    if cycles < 152:
        raise ValueError("need at least 152 full cycles")
    flip = CHANGES.get(word, {}).get(edit)
    windows = [(t, 0, 28) for t in range(11*cycles)]
    taps = [(c.tick, c.site, 1) for c in path if c.site is not None]
    engine, rows = sample(x, windows, backend, flip=flip)
    observed = sample(x, taps, backend, flip=flip)[1] if taps else []
    for (t, site, _), u in zip(taps, observed, strict=True):
        if flip is None or t <= flip[0]:
            assert int(u) == (evolve(bits(word), t) >> (site-49-t) & 1)
    last = path[-1]
    r = verify(engine, rows)
    if edit is None:
        assert last.marked == (r.stop is not None)
        if last.marked:
            assert last.tick < 11*r.launch < r.stop
    if edit in ("writer", "child", "marked"):
        _conflicts(x, word, last.tick, flip, backend)
    expected = DATES[word] if edit is None or edit == "late" else (
        DATES["01"] if word == "11" else None)
    assert r.stop == expected
    if r.stop is None:
        assert "".join(z[3] for z in rows) == EARLY*cycles
    return Result(word, edit, flip, last.tick if last.marked else None,
                  last.site if last.marked else None,
                  11*r.launch if r.launch is not None else None,
                  r.operand, r.stop, engine)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--edits", action="store_true")
    parser.add_argument("--cycles", type=int, default=160)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in DATES if args.word is None else [args.word]:
        print(replay(word, cycles=args.cycles, backend=args.backend))
        if args.edits:
            for edit in CHANGES.get(word, {}):
                print(replay(word, edit=edit, cycles=args.cycles, backend=args.backend))


if __name__ == "__main__":
    main()
