"""A stationary pair loop on Rule 30 with a site-2 detector.

Default runs have no edits. The optional pair history and veto are
separate controlled tests that modify the indicated physical cells.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_drift_scan.compass_queue_flare_drift_scan import FILL, LEFT as SCAN_LEFT, PROGRAM
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

LEFT = "".join(bit(79-i) for i in range(143))
SITES = (3, 4, 8, 9)
TABLE = {
    15: (0, "01"), 16: (1, "1"),
    14: (0, "00"), 18: (1, "0"), 22: (0, ""),
    10: (0, "10"), 26: (1, "00"), 30: (0, "0"), 6: (1, ""),
    11: (0, "11"), 24: (1, "10"), 27: (0, "001"), 28: (1, "01"),
    5: (0, "1"), 13: (1, "0"), 20: (0, ""),
}


def pair(word):
    if len(binary(word)) != 2:
        raise ValueError("expected a pair of bits")
    return word


def install(word, q=0):
    a, b = pair(word)
    return Row(f"{b}1001{1-int(a)}110000", 3+286*natural(q), LEFT, "0")


def changes(t, offset, word, child=False):
    a, b = pair(word)
    return [(t+int(child), offset+s+int(child))
            for s, changed in ((3, b == "0"), (8, a == "1")) if changed]


def prepare(word, q, history, veto):
    offset = 286*natural(q)
    if len(binary(history)) % 2:
        raise ValueError("history must contain whole pairs")
    if not history and veto is None:
        return install(word, q), 0, ()
    if veto is None:
        row, start, edits = install("01", q), 0, []
    else:
        row = Row("0", 26+286*(q+natural(veto)), SCAN_LEFT, FILL[1:144])
        start = 45+572*veto
        edits = [(start-10, 10+offset)]
    for j in range(len(history)//2):
        w = history[2*j:2*j+2]
        t = start+11*j
        edits += changes(t, offset, w)
        edits += changes(t, offset, w, child=True)
    t = start+11*(len(history)//2)
    edits += changes(t, offset, word)
    return row, start, tuple(edits)


@dataclass(frozen=True)
class Contact:
    tick: int
    key: int
    phase: int
    tape: str


@dataclass(frozen=True)
class Reading:
    runner: str
    edits: tuple[tuple[int, int], ...]
    returned: str
    contacts: tuple[Contact, ...]
    clock: str
    first: int | None


def replay(word, *, q=0, history="", veto=None, backend="auto"):
    row, start, edits = prepare(pair(word), q, history, veto)
    t0 = start+11*(len(history)//2)
    end = t0+572*q+66
    sites = [286*q+i for i in SITES]
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(t, i, 1) for t in range(start, t0+56) for i in sites]
    windows.sort()
    runner, bits = sample(row, windows, backend, flips=edits)
    d = {(t, i): int(b) for (t, i, _), b in zip(windows, bits)}
    clock = "".join(str(d[t, 2]) for t in range(end+1))
    alarm = first_end(clock, "00")
    phase = int(veto is None)
    ref = (BEAT*(end//11+2))[phase:phase+end+1]
    assert clock[:alarm] == ref[:alarm]
    if word == "01":
        assert alarm is None
    else:
        assert alarm == t0+572*q+(16 if word[1] == "1" else 5)
        assert ref[alarm] == "1"

    # The engine samples just before each edit. Read child bits before
    # restoring them and apply the final put to the launch sample only.
    returned = "".join(f"{d[t, sites[3]]}{1-d[t, sites[1]]}"
                       for t in range(start+1, t0, 11))
    assert returned == history
    applied = set(edits)
    for i in sites:
        d[t0, i] ^= (t0, i) in applied
    t = t0
    events = []
    for _ in range(11):
        high = t > 0 and clock[t-1:t+1] == "11"
        key = sum(d[t, i] << k for k, i in enumerate(sites))+16*int(high)
        p, w = TABLE[key]
        events.append(Contact(t, key, p, w))
        if not w:
            break
        t += {16: 10, 26: 2}.get(key, 1)
    assert [(e.phase, e.tape) for e in events] == list(PROGRAM.states(word, 10))
    assert events[-1].tape or events[-1].tick < alarm
    return Reading(runner, edits, returned, tuple(events), clock, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="01", choices=("00", "01", "10", "11"))
    parser.add_argument("--q", type=int, default=0, help="shift data 286 sites per unit")
    parser.add_argument("--history", default="", help="externally written, received and restored pairs")
    parser.add_argument("--veto", type=int, help="start with a Drift Switch veto on this command")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.word, q=args.q, history=args.history,
                    veto=args.veto, backend=args.backend)
    print(result.runner, len(result.edits), "external edits")
    if result.returned:
        print("returned before restoration", result.returned)
    print("tick key phase tape")
    for e in result.contacts:
        print(e.tick, e.key, e.phase, e.tape or "ε")
    print("first 00 at site 2", result.first)
