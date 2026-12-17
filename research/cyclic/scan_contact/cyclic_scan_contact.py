"""Observe the scan verdict at site 149 and test a single quiet-to-active edit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan.cyclic_scan import HEADER, HI, MARKER, WORDS, Trace, capture, match, pairs, report, seed, verify
from research.general.orbits.orbits import sample


SITE = 149
WEST = 60
OFFSET = SITE-WEST
REST = WORDS[0]*9


def contact(m):
    return 204+14297*m


@dataclass(frozen=True)
class Trial:
    tick: int
    strip: str
    plain: Trace
    edited: Trace | None

    @property
    def flag(self):
        return self.strip[OFFSET]


def replay(word, *, backend="auto"):
    """The native orbit runs unchanged. A separate trial diagnoses a zero flag."""
    m = len(pairs(word))
    tick, first = contact(m), report(m)
    plain = verify(word, backend=backend)
    _, (strip,) = sample(seed(word), [(tick, WEST, 234)], backend)
    positive = "1" not in word[::2]
    match(strip[OFFSET], str(int(positive)), "physical flag")
    if positive:
        match(strip[138-WEST:151-WEST], MARKER, "travelling marker")
        match(plain.temporal()[0], first+42, "first single-site match")
        return Trial(tick, strip, plain, None)

    match(strip, REST, "idle stock")
    match(strip[:OFFSET]+"1"+strip[OFFSET+1:], HEADER, "installed launch")
    edited = capture(word, backend=backend, flips=[(tick, SITE)])
    # No observed site can see the edit until the light cone reaches HI.
    bound = tick+SITE-HI
    match(plain.frames[:bound] == edited.frames[:bound], True, "common past")
    match(edited.alarms()[:1], [first], "first spatial match after edit")
    match(edited.temporal()[:1], [first+42], "first single-site match after edit")
    return Trial(tick, strip, plain, edited)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="011")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    trial = replay(args.word, backend=args.backend)
    print(f"Input {args.word!r}, site {SITE} at tick {trial.tick} reads {trial.flag}")
    for name, z in [("Ordinary", trial.plain), ("Single edit", trial.edited)]:
        if z is not None:
            print(f"{name} through tick {len(z.frames)-1}")
            print(f"  spatial hits         {z.alarms()}")
            print(f"  site −13 word starts {z.temporal()}")


if __name__ == "__main__":
    main()
