"""An injective input code for the editable eight-rule Latch with payload 010.

The source audit runs the literal binary tag system to the first repeated
configuration. The optional physical replay evolves the unedited Positive
board and checks both stationary detectors. The installer only inserts
padding and complements an input bit at a fixed position in each group.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import replay as raw_slots
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import tick
from research.general.rule30.rule30 import binary
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode

B = 524288
PLATE = 69537
SPARSE = 70515
PROGRAM = latch("010")


def pad(word, invert=True):
    """Map abcd to 0a0b(!c)d and the final z to 0z."""
    if len(binary(word)) < 5 or len(word) % 4 != 1:
        raise ValueError("use width 4n+1 for n >= 1")
    parts = []
    for i in range(0, len(word)-1, 4):
        a, b, c, d = word[i:i+4]
        parts.append("0"+a+"0"+b+str(int(c) ^ int(invert))+d)
    return "".join(parts)+"0"+word[-1]


def unpack(padded, invert=True):
    if len(binary(padded)) < 8 or len(padded) % 6 != 2:
        raise ValueError("invalid padded width")
    parts = []
    for i in range(0, len(padded)-2, 6):
        x, a, y, b, c, d = padded[i:i+6]
        if x+y != "00":
            raise ValueError("incorrect padding")
        parts.append(a+b+str(int(c) ^ int(invert))+d)
    if padded[-2] != "0":
        raise ValueError("incorrect last pair")
    return "".join(parts)+padded[-1]


@dataclass(frozen=True)
class Audit:
    first: int | None
    cycle: tuple[int, int]
    minimum: int


@dataclass(frozen=True)
class Pair:
    slot: int
    command: int
    phase4: str
    phase5: str
    written: int


def regenerated(word):
    """Read the actual phase-4/5 command pairs of the first regenerated tape."""
    pad(word)
    base = 20*len(word)
    end = base + 8*(2*(len(word)//4)-1)+2
    stream = enumerate(PROGRAM.states(encode(word), end))
    for j, (phase, tape) in stream:
        if j < base or (j-base) % 16 != 8:
            continue
        _, (phase5, following) = next(stream)
        _, (_, after) = next(stream)
        if phase != 4 or phase5 != 5:
            raise AssertionError(("phases", j, phase, phase5))
        yield Pair(6*((j-base)//16)+4, j, tape[0], following[0], len(after)-len(following)+1)


def source(word, limit=100000):
    """Check all starting positions through the first repeated tag state."""
    seen = {}
    heads = []
    minimum = len(word)*8
    for k, state in enumerate(PROGRAM.states(encode(word), limit)):
        if state in seen:
            start = seen[state]
            period = k-start
            extended = heads+[heads[start+i % period] for i in range(20)]
            first = next((j for j in range(k) if
                          extended[j] == extended[j+10] == extended[j+20] == "1"), None)
            return Audit(first, (start, period), minimum)
        if not state[1]:
            raise AssertionError("the Latch queue unexpectedly emptied")
        heads.append(state[1][0])
        minimum = min(minimum, len(state[1]))
        seen[state] = k
    raise ValueError("no repeated tag state within the command budget")


def turn(phase, word):
    """One complete sweep of the payload-010 source machine."""
    if phase:
        return (1 ^ (len(word) & 1),
                "".join("0" if i % 2 == 0 else "010" if b == "1" else ""
                        for i, b in enumerate(word)))
    return len(word) & 1, word[::2]


def protected(word):
    """Scope check used by the audit only, after construction."""
    return len(word) <= 21 or "1" not in word[2::4].strip("1")


def audit(word, limit=100000):
    p = pad(word)
    if unpack(p) != word:
        raise AssertionError("encoding failed to preserve a letter")
    saved = True
    tape = p
    pairs = {r.slot: r for r in regenerated(word)}
    for k in range(len(p)):
        if k % 6 == 4:
            j = 4*(k//6)+2
            if int(tape[0]) == int(word[j]) or saved != ("0" not in word[2:j:4]):
                raise AssertionError(("registers", k))
            r = pairs[k]
            if (r.phase4, r.phase5, r.written) != (tape[0], word[j], 36*int(word[j])):
                raise AssertionError(("regenerated tape", r))
        if k % 2 == 0 and tape[0] == "1":
            saved = False
        tape = tick(k, tape)
    if tape != "11"*word[2::4].count("0") or saved != (not tape):
        raise AssertionError("wrong generated pair count")
    second = turn(*turn(0, word))
    if second != (0, "0"+"".join("0100" if b == "1" else "0" for b in word[2::4])):
        raise AssertionError("wrong Latch generation")
    result = source(word, limit)
    if protected(word) and bool(tape) != (result.first is not None):
        raise AssertionError(("source disagreement", word, result))
    return result, bool(tape)


def replay(word, count=None, backend="auto", *, data="", limit=100000, scan=False):
    p = pad(word)
    count = len(p)+1 if count is None else count
    engine, slots = raw_slots(p, count, backend, data=data, positive=True, scan=scan)
    answer, high = audit(word, limit)
    for r in regenerated(word):
        if r.slot < count:
            slot = slots[r.slot]
            if slot.queue[0] != r.phase4 or slot.saved != ("0" not in word[2:4*(r.slot//6)+2:4]):
                raise AssertionError(("physical command", slot, r))
    for k, slot in enumerate(slots):
        if slot.pulse != (k >= len(p) and high):
            raise AssertionError(("stationary", word, k, slot))
    return engine, answer, tuple(B*k+PLATE for k, slot in enumerate(slots) if slot.pulse)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="00000")
    cli.add_argument("--raw", action="store_true", help="also evolve the physical Positive board")
    cli.add_argument("--count", type=int, help="number of physical slots")
    cli.add_argument("--scan", action="store_true", help="also test every stationary probe start")
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--limit", type=int, default=100000, help="tag command budget")
    opts = cli.parse_args()
    p = pad(opts.word)
    answer, positive = audit(opts.word, opts.limit)
    print("selected", opts.word[2::4], "padded", p, "in family", protected(opts.word))
    print("literal eight-rule source", answer)
    print("generated pairs", *regenerated(opts.word))
    print("first plate", B*len(p)+PLATE if positive else None,
          "first sparse probe", B*len(p)+SPARSE if positive else None)
    if opts.raw or opts.scan:
        engine, _, dates = replay(opts.word, opts.count, opts.backend,
                                  limit=opts.limit, scan=opts.scan)
        print(engine, "observed plate times", dates)


if __name__ == "__main__":
    main()
