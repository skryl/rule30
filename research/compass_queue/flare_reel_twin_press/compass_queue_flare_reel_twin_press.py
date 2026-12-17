"""One fixed two-site operation at a fixed tick, regardless of occupancy."""

from argparse import ArgumentParser

from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.compass_queue.flare_reel.compass_queue_flare_reel import PROGRAM, source
from research.compass_queue.flare_reel_twin.compass_queue_flare_reel_twin import Event, OPENING, Reading, install, panel
from research.general.orbits.orbits import sample


TABLE = {**OPENING, 0xDB5: "00000", 0xFF7: "100", 0x77F: "00100", 0x759: "101",
         0x5DB: "0000", 0x7FF: "0001", 0xF77: "0100", 0xB75: "0101"}
LATE = {0x165: "0101", 0x516: "101", 0x116: "001", 0x703: "01",
        0x707: "01", 0x770: "1", 0x370: "0"}


def decode(x, y, z):
    if not ((y | z) & 1):
        return ""
    key = x | y << 4 | z << 8
    return LATE.get(key & 0x777, TABLE.get(key, ""))


def observe(row, ticks, end, backend):
    # The runner accepts flips. Convert each of the two fixed assignments
    # at the write tick without looking at the source or any future row.
    flips = []
    for t in ticks:
        _, (r,) = sample(row, [(t, 9, 5)], backend, flips=flips)
        assert r[0] == "1"
        flips.append((t, 9))
        if r[4] == "0":
            flips.append((t, 13))
    runner, rows = sample(row, [(t, 1, 21) for t in range(end+1)], backend, flips=flips)
    for t in ticks:
        r = rows[t]
        rows[t] = r[:8]+"0"+r[9:12]+"1"+r[13:]
    return runner, rows


def replay(bits, k=0, m=0, *, presses=1, backend="auto"):
    row = install(bits)
    if presses > bits.count("1"):
        raise ValueError("cannot write after exhaustion")
    natural(k)
    natural(m)
    if presses not in (0, 1, 2):
        raise ValueError("expected zero, one or two presses")
    ticks = (18+22*k, 18+22*(k+1+m))[:presses]
    end = 17+22*(k+m+6)
    runner, rows = observe(row, ticks, end, backend)
    ts = [2, 4, 5, 8, 9, 12, 14, 15]
    for u in range(17, end, 22):
        ts.extend((u, u+1))
    ts.append(end)
    events = []
    for t in ts:
        x, y, z = map(panel, rows[t-2:t+1])
        w = decode(x, y, z)
        events.append(Event(t, x | y << 4 | z << 8, len(w) % 2, w))
        if not w:
            break
    clock = "".join(r[1] for r in rows)
    horizontal = next((t for t, r in enumerate(rows) if r[:3] == "000"), None)
    first = first_end(clock, "00")
    tape = source(bits)
    for i, e in enumerate(events):
        if e.tick in ticks:
            assert tape[0] == "1"
            tape = "0"+tape[1:]
        assert (e.phase, e.tape) == (i % 2, tape)
        if not tape:
            break
        tape = tape[1:]+(PROGRAM.rules[i % 2] if tape[0] == "1" else "")
    assert first == (events[-1].tick if not events[-1].tape else None)
    assert horizontal == (None if first is None else first-1)
    assert clock[:first] == (BEAT*(1+end//11))[:end+1][:first]
    return Reading(runner, tuple(events), clock, horizontal, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=("01", "10", "11"))
    parser.add_argument("--k", type=int, default=0)
    parser.add_argument("--m", type=int, default=0)
    parser.add_argument("--presses", type=int, choices=(0, 1, 2), default=1)
    parser.add_argument("--backend", default="auto")
    r = replay(**vars(parser.parse_args()))
    print(r.runner, "tick key phase tape")
    for e in r.contacts:
        print(e.tick, f"{e.key:03x}", e.phase, e.tape or "ε")
    print("first 00", r.vertical)
