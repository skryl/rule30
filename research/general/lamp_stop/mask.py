"""A single data packet per selected symbol and a fixed mask receiver.

The ordinary trace includes literal X slots and all alarm ticks. The optional
intervention flips the selected leading mark after its observation at age 137.
The adjacent unread packet and full register are checked at age 216.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.loom import COMMANDS, seed
from research.general.lamp_stop.plate import passes
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.trit_latch.trit_latch import PATTERN, TRIT
from research.track.spool.track_spool import X

PADS = (0, 5, 6, 40, 45, 46, 94)


def program(payload, word, mask, positive):
    """A fixed mask can have addresses beyond the supplied word."""
    binary(payload)
    mask = frozenset(mask)
    if any(not isinstance(i, int) or i < 0 for i in mask):
        raise ValueError("mask addresses must be nonnegative integers")
    blocks = ("12"[int(b)] + ("02010" if i in mask else "01201")
              for i, b in enumerate(binary(word)))
    return "00"*len(payload) + "".join(blocks) + ("0000" if positive else "0201")


def leading(payload, n, i):
    """Age 137 of data command i. The position depends on remaining length."""
    return 432*len(payload)+1296*i+137, 1+110*(6*(n-i)+4)-55


def slots(payload, n, i):
    """Each record begins with two mutually exclusive candidate marks."""
    t, j = leading(payload, n, i)
    yield 0, (t, j+20-134, 121)
    if payload:
        yield int(payload[0]), (t, j-134, 135)
    m = 2*len(payload)+6*n+4
    left = 1+110*m-326*(2*len(payload)+6*i+1)
    for k, b in enumerate(payload[1:], 1):
        yield int(b), (432*k, left+432*k, 95)


def project(digit, data):
    offsets = list(PADS)
    offsets.insert(digit, 74 if len(data) == 95 else len(data)-1)
    bits = "".join(data[i] for i in offsets)
    assert bits in ("00000000", X[digit])
    return bits if "1" in bits else ""


def substitute(payload, word):
    if payload and len(payload) % 2 == 0:
        return passes(payload, word)[0]
    return "".join(X[int(b)] for a in word for b in ("0" if a == "0" else payload)), 0


def expected(word, mask, positive, date, end):
    active = any(i in mask and b == "1" for i, b in enumerate(word))
    return tuple(range(date, end, 17)) if active == positive else ()


@dataclass(frozen=True)
class Report:
    backend: str
    commands: int
    substitution: tuple
    leading: str
    hits: tuple
    changed: tuple | None


def replay(payload, word, mask, positive=True, periods=3, backend="auto", *, edit=None):
    mask = frozenset(mask)
    commands = program(payload, word, mask, positive)
    n, m = len(word), len(commands)
    if edit is not None and not 0 <= edit < n:
        raise ValueError("edit must index a data packet")
    setup = seed(commands, periods)
    row = Row(setup.data[:-16]+TRIT.states[0], setup.start)
    date = 216*m+21
    end = date+17*periods
    phase = (216*(m-4)+2, 446, 1)
    clocks = [v for i in range(n) for v in slots(payload, n, i)]
    marks = [(*leading(payload, n, i), 1) for i in range(n)]
    windows = [(t, -6, 8) for t in range(end)]
    windows.extend([phase, *marks])
    windows.extend(v for _, v in clocks)
    stamp = None
    if edit is not None:
        stamp = leading(payload, n, edit)
        # register at origin(m-1) with an immediately adjacent A packet
        joint = stamp[0]+79, stamp[1]+55-110-326, 342
        windows.append(joint)
    windows.sort()

    def trace(flip=None):
        backend_name, data = sample(row, windows, backend, flip=flip)
        samples = dict(zip(windows, data))
        positions = "".join(samples[v] for v in marks)
        tape = "".join(project(d, samples[v]) for d, v in clocks)
        assert positions == word and (tape, 4*int(samples[phase])) == substitute(payload, word)
        hits = tuple(t for t in range(end) if samples[t, -6, 8] == PATTERN)
        if edit is not None:
            state = int(any(i in mask and b == "1" for i, b in enumerate(word[:edit])))
            bit = int(word[edit]) ^ (flip is not None)
            goal = TRIT.act(COMMANDS[1+bit], state)
            assert samples[joint] == TRIT.packet(COMMANDS[0])+TRIT.states[goal]
        return backend_name, positions, tape, hits

    name, positions, tape, hits = trace()
    assert hits == expected(word, mask, positive, date, end)
    changed = None
    if stamp is not None:
        _, _, _, changed = trace(stamp)
        other = word[:edit]+str(1-int(word[edit]))+word[edit+1:]
        assert changed == expected(other, mask, positive, date, end)
    return Report(name, m, (tape, 0), positions, hits, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload")
    parser.add_argument("word", help="selected binary symbols")
    parser.add_argument("mask", nargs="*", type=int, help="zero-based trigger addresses")
    parser.add_argument("--invert", action="store_true", help="fire if all addressed bits are low")
    parser.add_argument("--edit", type=int, help="toggle one generated lead on a second path")
    parser.add_argument("--periods", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.payload, args.word, args.mask, not args.invert,
                 args.periods, args.backend, edit=args.edit))
