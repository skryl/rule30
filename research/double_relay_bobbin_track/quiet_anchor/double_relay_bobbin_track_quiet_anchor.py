"""One calibrated raw report at each pair of tag generations.

Every tick on the retained band is evolved literally. The supplied small
Weave table emits a single 8-bit Y0 or four zeros. Both are consumed before
the next X opening. All probes, commands and optional edits use the same row.
"""

from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number, width
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import distance, walk

# write(p,0)=[some false], write(p,1)=[none], read(p,b)=[].
SMALL = ("00100000", "0000", "", "") * 2


class Command(NamedTuple):
    k: int
    tick: int
    site: int
    high: bool
    written: str


class Report(NamedTuple):
    visit: int
    k: int
    tick: int
    site: int
    high: bool
    commands: tuple


def offset(k):
    """Calibration uses only the fixed adjacent-pair reference."""
    bit = (walk(3, 1 << (k+1)) >> distance(k+2)) & 1
    return 1 if bit else 3


def trace(word, visits, *, rules=SMALL, loss=lambda j: 0, flip=None, last_commands=None):
    """Simulate ordered physical samples and a rolling absolute tail rank.

    flip is the index of one visit at which to reverse the diagnostic
    cell in the evolving row, before reading it. last_commands limits the
    number of read commands after the final requested report.
    """
    word = binary(word)
    if visits < 0 or len(rules) != 8:
        raise ValueError("need an eight-rule table and nonnegative visits")
    tape = encode(word)
    installed = age(0, tape)
    row = walk(3, installed)
    extent = width(-1-2*installed)
    k = elapsed = seen = slot = 0

    def sample(t, level, edit=False):
        nonlocal row, seen
        if t <= seen:
            raise ArithmeticError("unordered probe")
        d = distance(level)
        row = walk(row, t-seen)
        seen = t
        if edit:
            row ^= 1 << d
        return t-d, bool((row >> d) & 1)

    for j in range(visits):
        drop = loss(j)
        if drop < 0:
            raise ValueError("negative missed slot count")
        slot += drop
        start = k
        t = elapsed + ((offset(k) + 8*slot) << k)
        site, high = sample(t, k+2, j == flip)
        log = []
        for _ in range(2):
            end = extent
            for i in range(k, end):
                if j+1 == visits and last_commands == len(log):
                    yield Report(j, start, t, site, high, tuple(log))
                    return
                u = elapsed + ((5 + 8*slot) << i)
                pin, b = sample(u, i+1)
                app = rules[i % 8] if b else ""
                log.append(Command(i, u, pin, b, app))
                elapsed += ((1 if b else 3) << i) + (number(app) << (extent+1))
                extent += len(app)
            k = end
        yield Report(j, start, t, site, high, tuple(log))
        slot += 1


def verify(word, visits, *, rules=SMALL, loss=lambda j: 0):
    """Compare every report and resumed sample to a separate tag queue."""
    results = list(trace(word, visits, rules=rules, loss=loss))
    tape, k = encode(word), 0
    for entry in results:
        if entry.k != k or entry.high != (not tape):
            raise AssertionError((entry, k, tape))
        reads = iter(entry.commands)
        for _ in range(2):
            for _ in range(len(tape)):
                item = next(reads)
                high = tape[0] == "1"
                app = rules[k % 8] if high else ""
                if (item.k, item.high, item.written) != (k, high, app):
                    raise AssertionError((item, k, tape))
                tape = tape[1:] + app
                k += 1
        if next(reads, None) is not None:
            raise AssertionError("extra command")
    return results


def main():
    for word in ("0", "1"):
        print("input", word)
        for q in verify(word, 3):
            print(q.k, q.tick, q.site, int(q.high), len(q.commands))
    rules = track("00100").program.rules
    for f in (None, 0):
        q = next(trace("0", 1, rules=rules, flip=f, last_commands=2))
        print("edit", f, q.high, q.commands[:2])


if __name__ == "__main__":
    main()
