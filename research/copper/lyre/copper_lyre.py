"""Two-way tests for a finite input family of repeating 0110 writes.

The receiver uses only cell 2.  The source interpreter audits the orbit
after detection.  The board is the literal first-high Drift installer.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift_meet.compass_queue_flare_drift_meet import contact, date, install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, binary

LOW = "00111110"
HIGH = "01000000"
FLAG = "01101001"
PROGRAM = Program(("", FLAG, "", LOW, "", "", "", FLAG))


def padding(n, long=False):
    if n < 0:
        raise ValueError("negative width")
    return (1 << n)*n if long else 2*n


def encode(word, long=False):
    return install("0"*padding(len(binary(word)), long)+word)


def run_pass(tape):
    """Check an entire sweep of binary pops. Return every head and the new tape."""
    if not tape or len(tape) % 8:
        raise ValueError("expected nonempty eight-bit blocks")
    heads = []
    for i, (phase, current) in enumerate(PROGRAM.states(tape, len(tape))):
        if phase == 0 and i < len(tape):
            heads.append(current[:8])
    if i != len(tape) or phase:
        raise AssertionError("premature exhaustion")
    return tuple(heads), current


@dataclass(frozen=True)
class Crossing:
    blocks: int
    lane: int
    tick: int
    site: int  # first of the eight physical cells
    head: str


@dataclass(frozen=True)
class Replay:
    backend: str
    first: int | None
    through: int
    heads: tuple[Crossing, ...]
    cuts: int


def schedule(word, long=False):
    """Reference checkpoints. No schedule is consumed by the site-2 detector."""
    n = len(binary(word))
    if not n:
        return
    d = padding(n, long)
    initial = "".join(HIGH if b == "1" else LOW for b in word)
    _, tape = run_pass(initial)
    base = n
    for _ in range(n+1 if long else 2):
        heads, tape = run_pass(tape)
        q = d-base
        for j, head in enumerate(heads):
            t, site = contact(base+j+1, q)
            yield Crossing(base+j, q, t, site-1, head)
            if head == FLAG:
                break
        base += len(heads)


def replay(word, long=False, backend="auto", *, diagnostic=False):
    row = encode(word, long)
    n = len(word)
    d = padding(n, long)
    through = date(d+n)+11
    # This finite replay limit is set by width alone.  The Lean proof
    # covers the negative case and each veto for all time.
    used, alarm = first(row, "00", through, backend, site=2, vertical=True)
    heads = tuple(schedule(word, long))
    checks = [(a.tick, a.site, 8) for a in heads]
    if checks:
        _, actual = sample(row, checks, backend)
        if actual != [a.head for a in heads]:
            raise AssertionError((word, actual, heads))
    flags = [a for a in heads if a.head == FLAG]
    want = date(d+word.index("1")+1) if "1" in word else None
    if alarm != want or bool(flags) != bool(alarm):
        raise AssertionError((word, alarm, want, flags))
    cuts = 0
    if diagnostic:
        for k, a in enumerate(flags):
            flip = a.tick, a.site+1
            _, event = first(row, "00", through, backend, site=2, vertical=True, flip=flip)
            if event is not None:
                raise AssertionError(("unexpected delivery", word, a, event))
            later = [(b.tick, b.site, 8) for b in flags[k+1:]]
            if later and sample(row, later, backend, flip=flip)[1] != [LOW]*len(later):
                raise AssertionError(("downstream flag survived", word, a))
            cuts += 1
    return Replay(used, alarm, through, heads, cuts)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="011")
    p.add_argument("--long", action="store_true", help="include n+1 passes, O(n*2**n) space")
    p.add_argument("--backend", default="auto")
    p.add_argument("--diagnostic", action="store_true")
    args = p.parse_args()
    print(replay(args.word, args.long, args.backend, diagnostic=args.diagnostic))
