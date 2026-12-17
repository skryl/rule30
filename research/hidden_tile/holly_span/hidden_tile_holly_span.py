"""Three generated cyclic tag decisions wait behind an arbitrary older stream."""
from argparse import ArgumentParser

from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ROTATE, replay as physical

RULE = ("1", "01", "11", "", "01", "0")
TABLES = (0xE0, 0xD0, 0x52, 0x4A, 0x34, 0x02)
TAPES = (
    ("", "11", "01", "0111", "1", "111", "101", "10111"),
    ("", None, "1", "11", "1", "01", "111", "0111"),
    ("", "01", "1", None, "01", "1101", "101", "111"),
    ("", "1", "1010", "1", "0", "010", "110", None),
    ("", None, "10", "1", "0101", "101", None, "1"),
    ("", "101", None, "0101", None, "001", "01", None),
)


def controls(older, extra):
    if set(older)-{"0", "1"} or extra < 0:
        raise ValueError("expected a binary stream and nonnegative extra turns")
    out = [ROTATE, ROTATE, 15]
    for d in older:
        out.extend([15 if d == "1" else ROTATE, ROTATE, 15]*2)
    return tuple(out)+tuple(TABLES[i % 6] for i in range(extra))


def source(bits, older, turns):
    w = bits+"".join(d+"00000" for d in older)
    states = [w]
    for k in range(turns):
        w = w[1:]+(RULE[k % 6] if w.startswith("1") else "")
        states.append(w)
    return tuple(states)


def replay(bits, older="", extra=6, backend="auto"):
    if len(bits) != 3 or set(bits)-{"0", "1"}:
        raise ValueError("expected a three-bit prefix")
    program = controls(older, extra)
    r = physical(bits[:2]+str(1-int(bits[2])), program, backend=backend, scan=True)
    tapes = source(bits, older, len(program))
    if r.pins[:3] != tuple(map(int, bits)):
        raise AssertionError("initial admissions")
    for j, d in enumerate(older):
        k = 3+6*j
        if r.packets[k] != bits or (r.pins[k] ^ int(bits[0])) != int(d):
            raise AssertionError(("crossing", j))
    for j in range(extra+1):
        k = 3+6*len(older)+j
        if TAPES[j % 6][int(r.packets[k], 2)] != tapes[k]:
            raise AssertionError(("generated tape", k, tapes[k]))
    starts = set(r.starts)
    hits = tuple(t for t in r.starts if t+3*PERIOD in starts)
    expected = tuple(k*PERIOD+ANCHOR for k in range(len(program)-3) if not tapes[k])
    if hits != expected:
        raise AssertionError(("paired alarm", hits, expected))
    return r, tapes, hits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three initial decisions")
    parser.add_argument("older", nargs="?", default="", help="each digit d supplies d00000")
    parser.add_argument("--extra", type=int, default=6, help="turns after the input is deleted")
    args = parser.parse_args()
    try:
        r, tapes, hits = replay(args.bits, args.older, args.extra)
    except ValueError as e:
        parser.error(str(e))
    print(r.backend)
    print("turn  slots  pin  cyclic tag tape")
    for k, b in enumerate(r.pins):
        print(f"{k:4d}    {r.packets[k]}    {b}  {tapes[k] or 'ε'}")
    print("complete paired starts", hits)


if __name__ == "__main__":
    main()
