"""Two earlier misses, then a generated mark from either writer."""
from argparse import ArgumentParser

from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.free.quick_stop_free import EARLY, install, verify
from research.quick_stop.queue.quick_stop_queue import Command, Result
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(("", "10"))
STRIP = 0x995825FA1A5A8E
DATES = {
    "": None, "0000": None, "0001": 1319, "0100": 1110, "0101": 1055,
    "00000": None, "00001": 604, "00010": None, "00011": 417,
    "01000": None, "01001": 582, "01010": None, "01011": 1462,
}
CHANGES = {
    "0001": {"writer": (21, 110), "child": (157, 244)},
    "0100": {"writer": (3, 95), "child": (169, 256)},
    "0101": {"late": (665, 752)},
    "00001": {"direct": (45, 132)},
    "00011": {"late": (285, 372)},
    "01001": {"late": (297, 384)},
    "01011": {"late": (1305, 1392)},
}
# Proof witnesses for the post-edit moving frame.
GAPS = {
    ("0001", "writer"): (13, 4, 28, 0),
    ("0001", "child"): (61, 5, 26, 0),
    ("0100", "writer"): (173, 10, 16, 2),
    ("0100", "child"): (9, 5, 25, 0),
    ("00001", "direct"): (13, 5, 25, 0),
}


def body(w):
    return sum((1+int(b)) << i for i, b in enumerate(binary(w)))


def age(k, w):
    if k < 0:
        raise ValueError("negative command count")
    return (2*body(w)+5) << k


def bits(w):
    if not binary(w):
        return 0x100553BE04
    if len(w) not in (4, 5) or w[0] != "0" or w[2] != "0":
        raise ValueError("expected the empty tape, 0b0c or 0b0cd")
    z = 0x100553BE06 | int(w[1]) << 32 | int(w[3]) << 29
    return z if len(w) == 4 else (z ^ 0x5E4A14C) | int(w[4]) << 27


def encode(w):
    return install(STRIP | bits(w) << 59)


def decode(x):
    if not x[61]:
        return ""
    return f"0{x[92]}0{x[89]}" + ("" if x[62] else str(x[87]))


def tap(z, j):
    return (evolve(z, 1 << j) ^ z).bit_length()-1


def commands(word):
    """Include a generated write on each productive negative run."""
    z = bits(word)
    if z >> 36 != 1 or evolve(z, 1) >> 36 != 1:
        raise AssertionError("wrong raw program")
    path = []
    for i, (phase, w) in enumerate(PROGRAM.states(word, 5)):
        tick = age(i, w)-age(0, word)
        index = tap(z, i+1)
        if w and index < 0:
            raise AssertionError("tap outside the certified header")
        site = 60+index+tick if w else None
        marked = phase == 0 and w.startswith("1")
        path.append(Command(phase, w, tick, site, marked))
        if marked or not w:
            break
    return tuple(path)


def _conflict(x, w, t, edit, backend):
    """Verify a rightmost difference strictly between clock taps."""
    n, r, j, q = GAPS[w, edit]
    flip = CHANGES[w][edit]
    _, rows = sample(x, [(t, 60+t, 37)], backend, flip=flip)
    actual = int(rows[0][::-1], 2)
    if flip[0] == t:
        actual ^= 1 << (flip[1]-t-60)
    z = bits(w)
    assert (actual ^ evolve(z, n)).bit_length() == j+1
    assert tap(z, r+1) < j < tap(z, r)
    e = age(0, w)
    assert (e+n) % (1 << q) == 0
    assert r < 2*q+(e.bit_length()-1)+3


def replay(word, *, edit=None, cycles=150, backend="auto"):
    x = encode(word)
    path = commands(word)
    assert decode(x) == word
    if edit is not None and edit not in CHANGES.get(word, {}):
        raise ValueError("edit unavailable on this tape")
    if cycles < 138:
        raise ValueError("need at least 138 full cycles")
    flip = CHANGES.get(word, {}).get(edit)
    windows = [(t, 0, 28) for t in range(11*cycles)]
    taps = [(c.tick, c.site, 1) for c in path if c.site is not None]
    engine, rows = sample(x, windows, backend, flip=flip)
    observed = sample(x, taps, backend, flip=flip)[1] if taps else []
    for (t, site, _), u in zip(taps, observed, strict=True):
        if flip is None or t <= flip[0]:
            assert int(u) == (evolve(bits(word), t) >> (site-60-t) & 1)
    last = path[-1]
    r = verify(engine, rows)
    if edit is None:
        assert last.marked == (r.stop is not None)
        if last.marked:
            assert len(path) == 5 and last.tick < 11*r.launch < r.stop
    if (word, edit) in GAPS:
        _conflict(x, word, last.tick, edit, backend)
    if edit == "late":
        t, i = flip
        assert 4+DATES[word] < t+i
    assert r.stop == (DATES[word] if edit is None or edit == "late" else None)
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
    parser.add_argument("--cycles", type=int, default=150)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in DATES if args.word is None else [args.word]:
        print(replay(word, cycles=args.cycles, backend=args.backend))
        if args.edits:
            for edit in CHANGES.get(word, {}):
                print(replay(word, edit=edit, cycles=args.cycles, backend=args.backend))


if __name__ == "__main__":
    main()
