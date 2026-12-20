"""Two-way dispatch after a variable hold at phase four.

The high words below are acted on by a supplied sequence of phases.
A terminal timer, checked separately, can provide those phases on
one source orbit. No periodic supply of further commands is assumed.
"""
from argparse import ArgumentParser

from .bobbin_logic_return_fold import drive

FINISH = "4110"
PROFILES = (
    (
        "232432101211333113232132223013",
        "31332233331121022000013222301323243230231133310013220231001031323113310333323032",
        "2321321113232132301310013033331100333133000122302310010000101001031323113310333323032",
        "23022230102111303033211130322311323311230303223023232231001031323113310333323032",
        "23240132111403343343114100001223023113331134220333433310333323032",
    ),
    (
        "232132132310033003100033323023232231001031323113310333323032",
        "2302323301032130003101210000130303221320033310333323032",
        "113332301323031000122302310010000101001031323113310333323032",
        "23232233334043323032233100001223023113331134220333433310333323032",
        "23213230230132300310000122302310010000101001031323113310333323032",
    ),
)

def active(k):
    if k < 0:
        raise ValueError("age must be nonnegative")
    return "4" * (3*k+1) + "330" + FINISH


def unpack(profile):
    """Enter with phase zero and end with phase zero at age zero."""
    parts = []
    p = 0
    for d in map(int, profile):
        parts.append("1" * ((d-p-1) % 5) + "0")
        p = d
    return "".join(parts) + "1" * (-p % 5)


def block(f):
    """The common controller for the two independent output tapes."""
    if len(f) != 2 or any(set(x) - set("01234") for x in f):
        raise ValueError("provide two strings over residues 0 through 4")
    return "".join(unpack(PROFILES[i][d])
                   for i in range(2) for d in map(int, f[i]))


def readout(k, w, p=0):
    """Compute the weighted scan on 0/1 data, before FINISH."""
    if k < 0 or set(w) - set("01") or not 0 <= p <= 4:
        raise ValueError("expected a nonnegative age, binary data and a phase")
    out = []
    for letter in w:
        if letter == "1":
            p = (p+1) % 5
        else:
            p = (p+k+1) % 5
            out.append(str(p))
    return p, "".join(out)


def selected(f, k):
    """Cross-check the formula and direct evolution under supplied phases."""
    if k < 0 or k % 5 > 1:
        raise ValueError("age must be congruent to zero or one modulo five")
    w = block(f)
    p, data = readout(k, w)
    expected = f[k % 5]
    if p != 0 or drive(FINISH, data) != (FINISH, expected):
        raise AssertionError("weighted readout failed")
    phases = active(k)
    if drive(phases, w) != (phases, expected):
        raise AssertionError("supplied-history simulation failed")
    return expected


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("zero", help="output at k = 0 modulo 5")
    parser.add_argument("one", help="output at k = 1 modulo 5")
    parser.add_argument("--age", type=int, nargs="+", default=[0, 1, 5, 6])
    args = parser.parse_args()
    f = args.zero, args.one
    print(f"Common bank has {len(block(f))} high residues")
    for k in args.age:
        result = selected(f, k)
        print(f"Age {k} takes {3*k+8} sweeps and emits {result or 'the empty word'}")


if __name__ == "__main__":
    main()
