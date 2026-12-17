"""Recurrent nonlinear updates of three original Rule 30 rays.

This replays consecutive instructions in the compact layout. The separate
simultaneous layout and the long inter-sweep returns are proved in Lean.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward.overview.forward_gate import A, B

NAND = (
    "ABAAABAABBBBABABBAABBAAAAAAABB",
    "AABAAABBBBBAABAABBBAAABAAAAABB",
    "AAAABABABBBBABABBAABBAAAAAAABB",
    "AABAABABBBBAABAABBBAAABAAAAABB",
)
TRIPLES = (
    "ABABBAABAABABABBAABBBAAAAAAABB",
    "ABAABABBABABAAABABBBAAAAAAABBB",
    "ABABABABBAAABAAAABAABBABAAABBB",
    "AAAABABABBABABBABAAAABABAAABBB",
    "ABAAABAABBABABBAAABAABBABAAABB",
    "AAAAABABABABBAAABAAABBBBAAABBB",
    "AAAAABABBABABBAAABAAABBBBAAABB",
    "AAAAABAABABBAABBBAAABBBBAAAABB",
)
WIDTH, TICKS = 498, 324
RAYS = (0, 3, 4)


class Stage(NamedTuple):
    start: int
    ray: int
    incoming: int
    selector: int
    old: str
    writes: str
    first: str
    middle: str
    enable: int
    second: str
    target: int
    outgoing: int


def _binary(word, width):
    if len(word) != width or set(word) - {"0", "1"}:
        raise ValueError(f"expected {width} binary digits")


def write(old):
    """The first writes of the triple instruction, in physical order."""
    _binary(old, 3)
    d, a, b = map(int, old)
    return f"{d ^ (1-a)}{1-a}{1-b}"


def _packet(kind, word):
    _binary(word, 2 if kind == "nand" else 3)
    code = (NAND[int(word, 2)] if kind == "nand"
            else TRIPLES[int(write(word), 2)])
    bits = "".join(A if letter == "A" else B for letter in code)
    assert len(bits) == WIDTH
    return bits


def _view(row, pos):
    return "".join(str((row >> (pos + d)) & 1) for d in RAYS)


def _plant(row, pos, value):
    for offset, b in zip(RAYS, value):
        bit = 1 << (pos + offset)
        row = (row | bit) if b == "1" else (row & ~bit)
    return row


def update(value):
    """Target toggled by control OR. Both controls survive."""
    _binary(value, 3)
    p, q, r = map(int, value)
    return f"{p ^ (q | r)}{q}{r}"


def _enabled(x, y, q, r):
    if x == y:
        return q | (1 - r)
    return r if x else 1 - (q & r)


def replay(kind, words, *, initial=1, selectors=None, first=None, second=None):
    """Simulate one continuous ordinary orbit, or a specified diagnostic copy.

    'nand' takes packets (data z, NAND operand y). 'triples' takes the
    three desired old raw bits (d,a,b). The latter uses initial register 1.
    The optional maps specify replacements by zero-based instruction index.
    """
    if kind not in ("nand", "triples"):
        raise ValueError("expected 'nand' or 'triples'")
    selectors, first, second = selectors or {}, first or {}, second or {}
    if initial not in (0, 1):
        raise ValueError("expected initial register 0 or 1")
    if kind == "triples" and (initial != 1 or selectors):
        raise ValueError("the triples stream uses register 1 without selector edits")
    words = list(words)
    for edits in (selectors, first, second):
        if any(k not in range(len(words)) for k in edits):
            raise ValueError("edit outside program")
    if any(b not in (0, 1) for b in selectors.values()):
        raise ValueError("selector must be zero or one")
    for value in (*first.values(), *second.values()):
        _binary(value, 3)
    code = "".join(_packet(kind, word) for word in reversed(words))
    row = int((code + f"{initial}001")[::-1], 2)
    nand = kind == "nand"
    shift, tau = (393, 277) if nand else (404, 287)
    incoming = initial
    for i, word in enumerate(words):
        j = WIDTH * (len(words) - i)
        a = j - shift
        keep = (1 << (j - WIDTH)) - 1
        unread = row & keep
        assert (row >> j) & 15 == 8 + incoming
        b = selectors.get(i, incoming)
        if nand:
            z, y = map(int, word)
            expected = f"{z ^ b}{b}{y}"
            outgoing = 1 - (b & y)
        else:
            expected = write(word)
            outgoing = 1
        for dt in range(1, TICKS + 1):
            # Bit k here is physical cell k - len(code) + 324*i + dt.
            row ^= (row >> 1) | (row >> 2)
            if nand and dt == 36:
                assert (row >> (j - 55)) & 7 == 3 - 2 * incoming
            elif nand and dt == 37:
                assert (row >> (j - 55)) & 1 == incoming
                row ^= (b ^ incoming) << (j - 55)
            elif nand and dt == 266:
                assert (row >> a) & 1 == z
            elif nand and dt == 267:
                raw = _view(row, a)
                old = raw[0] + "-" + raw[2]
                assert old == f"{1-z}-{b}"
            elif not nand and dt == 286:
                old = _view(row, a)
                assert old == word
            elif dt == tau:
                writes = _view(row, a)
                assert writes == expected
                v = first.get(i, writes)
                if i in first:
                    row = _plant(row, a, v)
                assert _view(row, a) == v
            elif dt == tau + 2:
                middle = _view(row, a)
                assert middle == update(v)
                enable = int(((row >> (a + 1)) & 3) in (0, 3))
                _, q, r = map(int, v)
                assert enable == (_enabled(b, y, q, r) if nand else 1 - (q & r))
                u = second.get(i, middle)
                if i in second:
                    row = _plant(row, a, u)
                assert _view(row, a) == u
            elif dt == tau + 4:
                target = (row >> a) & 1
                p, q, r = map(int, u)
                assert target == p ^ (enable & (q | r))
                if not nand and i not in second:
                    p, q, r = map(int, v)
                    assert target == p ^ (q & r)
                if nand and i not in first and i not in second:
                    assert target == z ^ (b & y)
            elif nand and dt == 282 and i not in first and i not in second:
                assert (row >> a) & 1 == 1 - z
        assert (row >> (j - WIDTH)) & 15 == 8 + outgoing
        assert row & keep == unread
        yield Stage(TICKS * i, -WIDTH * i - shift, incoming, b, old, writes, v,
                    middle, enable, u, target, outgoing)
        incoming = outgoing


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("nand", "triples"))
    parser.add_argument("words", nargs="+")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    for flag, name in [("selector", "BIT"), ("first", "PQR"), ("second", "PQR")]:
        parser.add_argument("--" + flag, nargs=2, action="append", default=[],
                            metavar=("INDEX", name))
    args = parser.parse_args()
    try:
        states = list(replay(args.kind, args.words, initial=args.initial,
                             selectors={int(i): int(b) for i, b in args.selector},
                             first={int(i): v for i, v in args.first},
                             second={int(i): v for i, v in args.second}))
    except ValueError as exc:
        parser.error(str(exc))
    print("start    ray   in  sel  old  writes  first  middle  enable  second  target  out")
    for s in states:
        print(f"{s.start:5} {s.ray:6} {s.incoming:4} {s.selector:4}  {s.old} "
              f"{s.writes:>7} {s.first:>6} {s.middle:>7} {s.enable:7} "
              f"{s.second:>7} {s.target:7} {s.outgoing:4}")


if __name__ == "__main__":
    main()
