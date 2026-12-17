"""One assisted Rule 30 film, with moving readings and a fixed B75 pin.

The quick raw demo compresses the block size and tests ray extraction only.
The eight-phase replay uses the exact theorem's arithmetic, not raw giant orbits.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import body
from research.forward_loom.b75_meter.forward_loom_b75_meter import PHASE, PIN, UNIT, packet
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.clock.track_clock import accepted, detect, schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def mount(west, tape):
    prefix = packet(PHASE[0]).ljust(12, "0")
    return Row(west+prefix+"".join("0"+b for b in binary(tape))+"1", -len(west))


def boot(row):
    tape = []
    for site in range(12, row.start+len(row.data), 2):
        if row[site]:
            return "".join(tape), site
        tape.append(str(row[site+1]))
    raise ValueError("missing end of input marker")


def issue(rules, k, bit, date, extent, block=UNIT):
    added = rules[k % len(rules)] if bit else ""
    wait = ((1 if bit else 3) << (3*k)) + (body(added) << extent)
    return date + 8*block*wait, extent+3*len(added)


class Reading(NamedTuple):
    date: int
    offset: int
    site: int
    base: int
    current: int
    head: int


def probe(row, edge, k, date, pulses, block, backend):
    unit = (8*block) << (3*k)
    # Earlier and later frames are compared in the same moving coordinates.
    checks = [(unit+d*block, 6-2*unit, 1) for d in range(4)]
    checks += [(3*unit+d*block, 6, 1) for d in range(4)]
    _, check = sample(row, checks+[(date, PIN, 1)], backend, flips=pulses)
    if check[-1] != "1":
        raise ValueError(f"pin is low at {date}, compressed demo unavailable")
    for d in range(4):
        if check[d] != check[4+d]:
            delay = d*block
            break
    else:
        raise ValueError("no beacon mismatch on the compressed fixture")
    pulses.append((date, PIN))
    base = 3*unit+delay
    width = edge+base-5
    _, (old, now) = sample(row, [(unit+delay, 6-2*unit, width),
                                  (base, 6, width)], backend, flips=pulses)
    j = next(i for i in reversed(range(width)) if old[i] != now[i])
    site = 6+j
    _, (later,) = sample(row, [(date+delay, site+date-3*unit, 1)], backend, flips=pulses)
    return Reading(date, delay, site, int(now[j]), int(later), int(now[j] == later))


def replay(row, rules, commands, block=UNIT, backend="auto", cutoff=100000):
    """Compute each next date from sampled film bits. No evaluator supplies dates."""
    if commands < 0 or block <= 0 or not rules:
        raise ValueError("expected a nonnegative command count and positive block and rules")
    tape, edge = boot(row)
    date, extent = 8*block*(body(tape)+1), 3*len(tape)
    pulses, readings = [], []
    for k in range(commands):
        if extent <= 3*k or date+3*block > cutoff:
            raise ValueError("empty stage or horizon exceeds raw budget")
        reading = probe(row, edge, k, date, pulses, block, backend)
        readings.append(reading)
        date, extent = issue(rules, k, reading.head, date, extent, block)
    return readings


def pure_contacts(backend="auto"):
    """Exact one-tick pin contacts for each of the seven reachable phases."""
    pairs = {}
    for i, phase in enumerate(PHASE):
        row = Row("100"+packet(phase), PIN)
        for edit in (False, True):
            _, (pair,) = sample(row, [(1, -2, 2)], backend,
                                flip=(0, PIN) if edit else None)
            assert pair[0] == ("0" if edit else "1")
            assert (pair == "00") == (edit and accepted(i*UNIT))
            pairs[i, edit] = pair
    return pairs


def symbolic(payload, word, commands, backend="auto"):
    """Use the proved ray recurrence in place of advancing astronomical dates."""
    if commands < 0 or not binary(word):
        raise ValueError("expected a nonempty input and nonnegative command count")
    program = latch(payload)
    tape = encode(word)
    date, extent = 8*UNIT*(body(tape)+1), 3*len(tape)
    pairs = pure_contacts(backend)
    dates, marks, reference = [], [], []
    for k, ref in enumerate(schedule(program, word, commands)):
        unit = (8*UNIT) << (3*k)
        turns, rem = divmod(date-3*unit, 2*unit)
        head = int(turns % 2 == 0)
        assert turns > 0 and not rem and ref.head == str(head)
        if k:
            gap = date-dates[-1]
            pair = pairs[(gap//UNIT) % 7, True]
            assert (pair == "00") == accepted(ref.read-reference[-1])
            marks.append(pair == "00")
        dates.append(date)
        reference.append(ref.read)
        date, extent = issue(program.rules, k, head, date, extent)
    hits = [i for i in range(20, len(marks)) if marks[i] and marks[i-10] and marks[i-20]]
    assert hits == list(detect(reference)) == list(detect(dates))
    return dates, hits


def compressed(backend="auto"):
    """Small finite fixture. The 2^19-tick meter is not claimed at unit speed."""
    count = 4 if EXE.is_file() and backend != "python" else 1
    row = mount("10101100", "1")
    readings = replay(row, ("10", "1"), count, block=1, backend=backend)
    # Recheck all measurements in one raw call with the complete edit history.
    points = []
    for k, r in enumerate(readings):
        unit = 8 << (3*k)
        points.extend([(3*unit+r.offset, r.site, 1, r.base), (r.date, PIN, 1, 1),
                       (r.date+r.offset, r.site+r.date-3*unit, 1, r.current)])
    points.sort()
    engine, bits = sample(row, [point[:3] for point in points], backend,
                          flips=[(r.date, PIN) for r in readings])
    assert list(map(int, bits)) == [point[3] for point in points]
    return engine, readings


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--commands", type=int, default=360)
    args = parser.parse_args()
    mode, raw = compressed(args.backend)
    print("Compressed finite ray demo, no meter guarantee,", mode)
    for entry in raw:
        print(entry)
    print("Exact latch recurrence with raw B75 contacts, symbolic dates")
    for seed in ("00000", "00100"):
        times, hits = symbolic("010", seed, args.commands, args.backend)
        print(seed, len(times), "pulses, triple end indices", hits)
