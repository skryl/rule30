"""Six-phase generated trials on a single fixed four-site detector."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_bell.crest_relay.compass_bell_crest_relay import board, tape
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, binary

TABLE = Program(("100100100", "010000", "001000", "", "", ""))
FRAME = ("010000", "001000")
PANEL = "1100"
ROOT = "0011"


def source(word):
    """A word of length 2^d controls 2^d independent records."""
    m = len(binary(word))
    if not m or m & (m-1):
        raise ValueError("use a positive power of two data bits")
    return "100100"*m + "".join(FRAME[int(b)] for b in word)


def plan(size):
    """Lengths only. No simulation, count of ones or first-one search."""
    if size <= 0 or size & (size-1):
        raise ValueError("expected a positive power of two")
    count, base = size, 0
    while True:
        base += count + size
        if count % 2:
            return base + (3*count-1)//2
        count = 3*count//2


def install(word):
    """Express each flag in one position of the double-spaced Relay row."""
    n = plan(len(binary(word)))
    fields = word[0] + word[1:].translate(str.maketrans("01", "10")) + "1"*(n-len(word))
    return board(tape("1".join(fields)+"1", "1"))


@dataclass(frozen=True)
class Trace:
    generation: int
    patch: int
    trials: int
    step: int | None
    alarm: int | None
    relay: int | None
    through: int
    engine: str


def replay(word, *, backend="auto", edits=False, extra=4):
    """Run through the whole choice interval or a few rounds into silence."""
    w = source(word)
    m, d = len(word), len(word).bit_length()-1
    n = plan(m)
    if extra < 0:
        raise ValueError("negative number of extra trials")
    x = install(word)
    if len(x.data) != 1435+3212*n:
        raise AssertionError("bad installation width")
    if any(x[9+143*(2*n+2*i)+12+int(i > 0)] != (int(b) ^ int(i > 0))
           for i, b in enumerate(word)):
        raise AssertionError("wrong physical input")
    trials, expected = [], None
    # Compare against a literal execution of the six-phase source.
    last = n+m+extra-1
    for j, (q, live) in enumerate(TABLE.states(w, 6*last+5)):
        if not live:
            raise AssertionError("unexpected empty tape")
        if q == 5:
            trials.append(int(live[0]))
            if live[0] == "1":
                expected = j
                break
    if word.find("1") >= 0:
        if expected != 6*(n+word.index("1"))+5:
            raise AssertionError("wrong generation or wrong marked bit")
    elif expected is not None:
        raise AssertionError("unexpected mark")
    end = 40+572*last
    engine, hit = first(x, PANEL, end, backend, site=7)
    _, relay = first(x, ROOT, end, backend, site=-2)
    desired = 24+572*(expected//6) if expected is not None else None
    if hit != desired or relay != (desired+16 if desired is not None else None):
        raise AssertionError((word, expected, desired, hit, relay))
    slots = [(24+572*k, 7, 4) for k in range(len(trials))]
    _, observed = sample(x, slots, backend)
    for (t, _, _), bit, raw in zip(slots, trials, observed, strict=True):
        if raw != "110"+str(1-bit):
            raise AssertionError((word, t, bit, raw))
        if edits:
            _, actual = first(x, ROOT, end, backend, site=-2, flip=(t, 10))
            if actual != (None if bit else t+16):
                raise AssertionError((word, t, bit, actual))
            # Native sampling is just before a same-tick change. Toggle
            # its visible bit explicitly, then let the orbit run by itself.
            if (raw[:3]+str(bit) == PANEL) != (not bit):
                raise AssertionError("incorrect edited panel")
            if bit:
                _, later = sample(x, ((s, 7, 4) for s in range(t+1, end+1)),
                                  backend, flip=(t, 10))
                if PANEL in later:
                    raise AssertionError("the veto failed later")
    return Trace(d+1, len(x.data), len(trials), expected, hit, relay, end, engine)


def main():
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("word", nargs="?")
    group.add_argument("--all", type=int, metavar="WIDTH", help="test every word of this width")
    p.add_argument("--edits", action="store_true", help="flip each trial separately")
    p.add_argument("--extra", type=int, default=4)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = p.parse_args()
    try:
        if args.all is not None:
            plan(args.all)
            words = map("".join, product("01", repeat=args.all))
        else:
            words = [args.word]
        for w in words:
            print(w, replay(w, edits=args.edits, backend=args.backend, extra=args.extra), flush=True)
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
