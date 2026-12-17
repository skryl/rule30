"""Read an ordinary 0011 alarm for an unbounded family of cyclic tag tapes.

The encoder puts raw input bits in a periodic background. No position of
a first mark is supplied. Use --diagnostic for a *separate* run with the
single receiving cell changed immediately after a natural observation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

TABLE = Program(("1", "1", "01"))
LEFT = "".join(bit(46-j) for j in range(143))


def tape(blocks, last):
    if not binary(blocks) or last not in ("0", "1"):
        raise ValueError("one or more block bits and one final bit required")
    return "".join(b+"01" for b in blocks)+last


def family(word):
    return (len(binary(word)) >= 4 and len(word) % 3 == 1 and
            all(word[j+1:j+3] == "01" for j in range(0, len(word)-1, 3)))


def words(n):
    for bits in product("01", repeat=n+1):
        yield tape("".join(bits[:-1]), bits[-1])


def anchor(k):
    return 9+143*k


def cap(n):
    return 123+286*n


def end(n):
    return 1443+1606*n


def board(word):
    """Total encoder, including the behavior on out-of-family inputs."""
    n = len(binary(word))//3
    payload = [bit(47+j) for j in range(cap(n)-9)]
    for i, raw in enumerate(word[::3]):
        payload[anchor(n+i)-9+12+(i > 0)] = raw
    return Row("".join(payload)+f"{176:08b}"[::-1]+"0"*(end(n)-cap(n)-8)+"1", 9, LEFT)


def stamp(j):
    return 286*(j//3)+22*(j % 3)


def probe(k):
    return 22+286*k


@dataclass(frozen=True)
class Result:
    backend: str
    tape: str
    patch: int
    marks_checked: int
    first_mark: int | None
    first_alarm: int | None
    changed_at: int | None
    first_after_change: int | None
    through: int


def replay(word, diagnostic=False, backend="auto", extra=2):
    if not family(word) or extra < 0:
        raise ValueError("expected a tape of the form (b01)+ c and nonnegative extra count")
    x = board(word)
    n = len(word)//3
    through = 40+286*(2*n+extra)
    windows = [(t, -2, 15) for t in range(through+1)]
    mode, rows = sample(x, windows, backend)
    first = next((t for t, s in enumerate(rows) if s[:4] == "0011"), None)

    # Only after reading the whole ordinary orbit, compare its natural
    # pin and report with the actual queue of the cyclic tag program.
    mark, checks, written = None, 0, ""
    for j, (phase, rem) in enumerate(TABLE.states(word, 3*(2*n+extra)+1)):
        if not rem or rem != (word+written)[j:]:
            raise AssertionError(("wrong source accounting", j))
        if phase == 1:
            t = stamp(j)
            checks += 1
            if rows[t-1][14] != "1" or rows[t][14] == rem[0]:
                raise AssertionError(("physical head", j, t))
            if rem[0] == "1":
                if j < len(word) or written[j-len(word)] != "1":
                    raise AssertionError("not a generated mark")
                mark = j
                break
        if rem[0] == "1":
            written += TABLE.rules[phase]
    if first != (None if mark is None else stamp(mark)+18):
        raise AssertionError(("stationary alarm", first, mark))

    changed = later = None
    if diagnostic:
        changed = stamp(mark) if mark is not None else probe(2*n)
        _, edited = sample(x, windows, backend, flip=(changed, 12))
        if edited[:changed+1] != rows[:changed+1]:
            raise AssertionError("intervention affected its own past")
        later = next((t for t, s in enumerate(edited) if s[:4] == "0011"), None)
        if mark is None and later != changed+18:
            raise AssertionError("lost induced report")
        if mark is not None and later is not None and later < changed+29:
            raise AssertionError("lost suppression interval")
    return Result(mode, word, len(x.data), checks, mark, first, changed, later, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", default="0110")
    parser.add_argument("--last", default="1")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", type=int, metavar="N", help="replay every tape with 1..N blocks")
    args = parser.parse_args()
    if args.all is None:
        print(replay(tape(args.blocks, args.last), args.diagnostic, args.backend))
    else:
        for count in range(1, args.all+1):
            cases = [replay(s, args.diagnostic, args.backend) for s in words(count)]
            dates = sorted({r.first_mark for r in cases if r.first_mark is not None})
            print(count, "blocks", len(cases), "tapes", "marks", dates,
                  "quiet", sum(r.first_alarm is None for r in cases))
