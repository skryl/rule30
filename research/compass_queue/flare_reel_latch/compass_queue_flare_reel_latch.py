"""Two generated pairs with a local decoder and two optional high clears.

The alarm observes the unmodified receiver throughout. All x9 writes are
explicit external interventions. The observer uses the low contact's x7
to pick the high tick and never receives the intervention flags.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.compass_queue.flare_reel.compass_queue_flare_reel import PROGRAM, due, install
from research.compass_queue.flare_reel_full.compass_queue_flare_reel_full import install as full_install, tick
from research.compass_queue.flare_reel_serial.compass_queue_flare_reel_serial import controls
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Event:
    tick: int
    panel: str
    phase: int
    tape: str


@dataclass(frozen=True)
class Reading:
    runner: str
    contacts: tuple[Event, ...]
    clock: str
    horizontal: int | None
    vertical: int | None


def decode(panel):
    low, empty, one, head = panel
    if empty == "1":
        return 0, ""
    tail = "" if one == "1" else "01"
    return (0, "01"+tail) if low == "1" else (1, head+tail)


def read(rows, start, pairs):
    """Current contact, current raw row. No saved count or input vector."""
    def event(t):
        panel = "".join(rows[t][x-1] for x in (3, 4, 7, 9))
        return Event(t, panel, *decode(panel))

    for i in range(pairs+1):
        low = event(start+22*i)
        yield low
        if not low.tape or i == pairs:
            return
        yield event(low.tick+(3 if low.panel[2] == "1" else 1))


def observe(row, start, pairs, edits, *, backend="auto"):
    q = [(t, 1, 9) for t in range(start+22*pairs+1)]
    runner, raw = sample(row, q, backend, flips=edits)
    # The runner samples before applying same-tick flips. Install the
    # physically specified post-write row for the strobe on that tick.
    # Subsequent ticks and all receiver bits come straight from the runner.
    rows = raw.copy()
    for t, x in edits:
        if x == 9:
            assert rows[t][8] == "1"
            rows[t] = rows[t][:8]+"0"
    for t, x in edits:
        if x == 9:
            left, center, right = map(int, rows[t][6:9])
            assert right == 0 and center == 0
            assert int(raw[t+1][7]) == (left ^ (center | right))
    clock = "".join(r[1] for r in raw)
    horizontal = next((t for t, r in enumerate(raw) if r[:3] == "000"), None)
    contacts = tuple(read(rows, start, pairs))
    return Reading(runner, contacts, clock, horizontal, first_end(clock, "00"))


def replay(bits, m=0, k=0, *, serial=False, clears=2, backend="auto"):
    n = len(binary(bits))
    natural(m)
    natural(k)
    if clears not in (0, 1, 2):
        raise ValueError("expected nonnegative waits and 0, 1 or 2 clears")
    if serial:
        if bits.count("1") != 2:
            raise ValueError("exactly two serial writes must be high")
        row, edits, start = install("10"*n), controls(bits), due(n)
    else:
        if n % 2 or bits[1::2].count("1") != 2:
            raise ValueError("expected an even word with two odd-indexed ones")
        row, edits, start = full_install(bits), [], tick(n, 4*n+2)
    pairs = m+k+2
    edits += [(start+22*m+1, 9), (start+22*(m+k+1)+3, 9)][:clears]
    result = observe(row, start, pairs, edits, backend=backend)
    tape = "0101"
    for j, event in enumerate(result.contacts):
        if j % 2 and (event.tick, 9) in edits:
            assert tape[0] == "1"
            tape = "0"+tape[1:]
        assert (event.phase, event.tape) == (j % 2, tape)
        if tape:
            tape = tape[1:]+(PROGRAM.rules[j % 2] if tape[0] == "1" else "")
    assert len(result.contacts) == 2*pairs+1
    end = start+22*pairs
    assert result.vertical == (end if clears == 2 else None)
    assert result.horizontal == (end-1 if clears == 2 else None)
    assert result.contacts[-1].tape == "01"*(2-clears)
    clock = (BEAT*(1+end//11))[:end+1]
    assert result.clock[:result.vertical] == clock[:result.vertical]
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--serial", action="store_true")
    parser.add_argument("--m", type=int, default=0)
    parser.add_argument("--k", type=int, default=0)
    parser.add_argument("--clears", type=int, choices=(0, 1, 2), default=2)
    parser.add_argument("--backend", default="auto")
    r = replay(**vars(parser.parse_args()))
    print(r.runner, "tick  x3,4,7,9  phase  tape")
    for e in r.contacts:
        print(e.tick, e.panel, e.phase, e.tape or "ε")
    print("first spatial 000", r.horizontal, "first vertical 00", r.vertical)
