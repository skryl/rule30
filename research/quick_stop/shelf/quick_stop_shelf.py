"""Three raw candidates with any number of productive unmarked pairs."""
from argparse import ArgumentParser

from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import cover
from research.quick_stop.binary.quick_stop_binary import PROGRAM, age, tap
from research.quick_stop.free.quick_stop_free import EARLY, install, verify
from research.quick_stop.queue.quick_stop_queue import Command, Result
from research.general.rule30.rule30 import binary

SITES = (87, 86, 84, 83, 81)
START = 4096
STRIP = 0xCF6A2E21A5A8E
# Tick, moving site, rightmost difference, enclosing tap index, comparison time.
GAPS = {
    "10000": (0, 87, 28, 4, 26),
    "10001": (0, 87, 28, 4, 26),
    "10100": (0, 87, 22, 7, 122),
    "10101": (0, 87, 26, 5, 58),
    "00100": (9, 93, 25, 5, 17),
    "00101": (9, 93, 25, 5, 17),
    "00001": (45, 126, 26, 5, 13),
}


def tape(head, data=""):
    """Insert the fixed phase spacers in three candidates and a payload."""
    if len(binary(head)) != 3:
        raise ValueError("three head bits required")
    return "0".join(head) + "".join(b+"0" for b in binary(data))


def bits(w):
    if len(binary(w)) < 5 or w != tape(w[:5:2], w[5::2]):
        raise ValueError("expected a0b0c followed by zero or more pairs x0")
    return 0x1014B19F9B | int(w[0]) << 33 | int(w[2]) << 30 | int(w[4]) << 27


def encode(w):
    z = STRIP | bits(w) << 53
    return install(z | int((w[5:]+"1")[::-1], 2) << (START-1))


def decode(x):
    """Read the initial raw digits using only the rightmost one as delimiter."""
    end = x.start + x.data.rfind("1")
    if x.right != "0" or end < START:
        raise ValueError("missing final marker")
    w = "".join(str(x[i]) for i in SITES) + "".join(str(x[i]) for i in range(START, end))
    bits(w)
    return w


def commands(w):
    """The near reader is certified for the first five commands."""
    z = bits(w)
    assert [54+tap(z, i+1) for i in range(5)] == list(SITES)
    path = []
    for i, (phase, v) in enumerate(PROGRAM.states(w, 4)):
        t = age(i, v)-age(0, w)
        marked = phase == 0 and v.startswith("1")
        path.append(Command(phase, v, t, SITES[i]+t, marked))
        if marked:
            break
    return tuple(path)


def _check_prefix(w, x, path, backend):
    end = START+len(w)-5
    ts = [(u.tick, 54+u.tick, end-54+2) for u in path]
    _, rows = sample(x, ts, backend)
    for i, (u, row) in enumerate(zip(path, rows, strict=True)):
        assert row[36:38] == row[-2:] == "10"
        assert int(row[:37][::-1], 2) == evolve(bits(w), u.tick)
        assert int(row[SITES[i]-54]) == (int(w[i]) ^ (i == 2))


def _gap(w):
    t, site, j, r, n = GAPS[w[:5]]
    z = bits(w)
    changed = evolve(z, t) ^ 1 << (site-54-t)
    assert (changed ^ evolve(z, n)).bit_length() == j+1
    assert tap(z, r+1) < j < tap(z, r)
    assert r < age(0, w).bit_length()+2
    return t, site


def expected(w):
    bits(w)
    if w[0] == "1":
        return 252
    if w[2] == "1":
        return 384 if w[4] == "1" else 450
    return 813 if w[4] == "1" else None


def replay(w, *, edit=False, cycles=88, backend="auto"):
    """Measure the fixed oscillator. Optional intervention at the live inner tap."""
    x = encode(w)
    assert decode(x) == w
    path = commands(w)
    _check_prefix(w, x, path, backend)
    last = path[-1]
    if edit and not last.marked:
        raise ValueError("no marked command")
    if cycles < 80:
        raise ValueError("need at least 80 cycles for a post-break window")
    flip = _gap(w) if edit else None
    if flip:
        assert flip == (last.tick, last.site)
    engine, rows = sample(x, [(i, 0, 36) for i in range(11*cycles)], backend, flip=flip)
    r = verify(engine, rows)
    date = expected(w)
    if edit:
        date = expected("0"+w[1:]) if w[0] == "1" else None
    assert r.stop == date
    if date is None:
        assert "".join(row[3] for row in rows) == EARLY*cycles
        assert int(rows[-11][1:][::-1], 2) in cover(False)[0][1]
    else:
        assert last.tick < 11*r.launch < date
    return Result(w, "marked" if edit else None, flip,
                  last.tick if last.marked else None, last.site if last.marked else None,
                  11*r.launch if r.launch is not None else None, r.operand, r.stop, engine)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--edits", action="store_true")
    parser.add_argument("--cycles", type=int, default=88)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    examples = [tape(f"{i:03b}", "101") for i in range(8)]
    for w in examples if args.word is None else [args.word]:
        print(replay(w, cycles=args.cycles, backend=args.backend))
        if args.edits and w[:5] in GAPS:
            print(replay(w, edit=True, cycles=args.cycles, backend=args.backend))


if __name__ == "__main__":
    main()
