"""Read independent CTS letters, issue appendants, and listen on two fixed columns.

Use 0 for a 100 sender, 1 for a 001 sender. The first generated 110
breaks the two stationary rhythms. This signals eventual exhaustion
when at most one sender is 001. Multiple marks can produce unbounded growth.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import _panel, stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

CTS = Program(("100", "0", "110"))


@dataclass(frozen=True)
class Board:
    row: Row
    pairs: tuple[str, ...]
    serial: bool

    @property
    def n(self):
        return len(self.pairs)

    @property
    def g(self):
        return 2 * self.n if self.serial else 2

    @property
    def station(self):
        return 15 * self.g * self.n

    def loc(self, i):
        return 15 * self.g * (self.n + i + 1)

    def k(self, i):
        return 2 * i + 1 if self.serial else 1

    def timer(self, j):
        return 4 + 30 * self.g * (j + 1)

    def pin(self, i, k):
        return self.loc(i) - 3 * k

    def hand(self, i, k):
        return 4 + 6 * k, self.pin(i, k) + 2


def bank(pairs, *, serial=True):
    """Insert the operands without inspecting their gate results."""
    pairs = tuple(pairs)
    if not pairs or any(word not in ("00", "01", "10", "11") for word in pairs):
        raise ValueError("expected one or more raw pairs")
    n = len(pairs)
    pitch = 30 * n if serial else 30
    start = pitch * (n + 1) + 2
    filler = stock(start + 2, pitch - 2)
    return Board(_panel(filler.join(pairs), start), pairs, serial)


def board(bits, *, serial=True):
    """The direct code changes only site loc(i)+3 for each 001 sender."""
    return bank(("00" if b == "1" else "01" for b in binary(bits)), serial=serial)


def sent(bits):
    return "".join("100" if b == "0" else "001" for b in bits)


def expected(bits):
    return "".join("1" + b + "0" for b in bits)


def source(bits):
    """Exact CTS trajectory through a repeated state or a finite check bound."""
    seen = set()
    heads = []
    outputs = []
    for j, (phase, tape) in enumerate(CTS.states(sent(bits), 13 * len(bits) + 4)):
        if not tape:
            return "".join(heads), "".join(outputs[:3 * len(bits)]), j
        if (phase, tape) in seen and j >= 6 * len(bits):
            return "".join(heads), "".join(outputs[:3 * len(bits)]), "cycle"
        if (j >= 6 * len(bits) and phase == 2 and len(tape) % 3 == 0
                and all(tape[k:k + 3] in ("100", "110") for k in range(0, len(tape), 3))):
            return "".join(heads), "".join(outputs[:3 * len(bits)]), "phase-2 growth"
        seen.add((phase, tape))
        heads.append(tape[0])
        outputs.append(CTS.rules[phase] if tape[0] == "1" else "")
    return "".join(heads), "".join(outputs[:3 * len(bits)]), "unchecked"


def _sender(d, t):
    return (t - 2, d + 3), (t - 1, d - 1), (t, d + 2)


def _receive(d, t):
    return (t - 2, d), (t, d + 2), (t + 1, d)


def _first(column, word):
    pos = column.find(word)
    return None if pos < 0 else pos


@dataclass(frozen=True)
class Trace:
    initial: str
    appendants: str
    mask: str
    receiver: str
    sender_11: int | None
    receiver_11: int | None
    alarm_00: int | None
    source_halt: int | str
    columns: tuple[str, str, str]
    intervention: tuple[int, int] | None


def replay(b, *, backend="auto", edit=None, rung=None):
    """Collect literal columns on an input-independent horizon.

    For the separate intervention, edit=i toggles the middle cell of
    appendant i when it is written. An explicit rung selects a different
    exposed handoff of the same slot. A changed run is compared only
    through its own two target verdicts.
    """
    n = b.n
    mask = "".join(str(int(u == "1" or v == "0")) for u, v in b.pairs)
    end = b.timer(2 * n - 1) + 2
    flip = None
    if edit is not None:
        if edit not in range(n) or "1" in mask[:edit]:
            raise ValueError("choose a slot no later than the first high")
        if rung is None:
            rung = b.k(edit) + 1
        if rung not in range(5 * b.g * (n + edit + 1)):
            raise ValueError("choose a handoff strictly before receipt")
        flip = b.hand(edit, rung)
    elif rung is not None:
        raise ValueError("a rung needs an edit slot")
    sites = b.station + 2, 2, 0
    coords = {(t, x) for t in range(end + 1) for x in sites}
    local, written, sends, receives = [], [], [], []
    for i in range(n):
        k = b.k(i)
        local.extend(_sender(b.pin(i, k), 4 + 6 * k))
        written.extend(_receive(b.pin(i, k + 1), 4 + 6 * (k + 1)))
        sends.extend(_sender(b.station, b.timer(i)))
        receives.extend(_receive(0, b.timer(n + i)))
        coords.add(b.hand(i, 0))
    for group in local, written, sends, receives:
        coords.update(group)
    points = sorted(coords)
    _, samples = sample(b.row, [(t, x, 1) for t, x in points], backend, flip=flip)
    raw = dict(zip(points, samples))

    def read(group):
        return "".join(raw[z] for z in group)

    cols = tuple(read((t, x) for t in range(end + 1)) for x in sites)
    pulse, receipt = (_first(col, "11") for col in cols[:2])
    alarm = _first(cols[2], "00")
    initial, appendants, received = read(local), read(written), read(receives)
    _, issue, halt = source(mask)
    if flip is None:
        gates = read(b.hand(i, 0) for i in range(n))
        if gates != mask or initial != sent(mask) or appendants != issue:
            raise AssertionError(("bad gate, sender or write", gates, initial, appendants, issue))
        i = mask.find("1")
        m = n if i < 0 else i + 1
        if read(sends)[:3 * m] != initial[:3 * m] or received[:3 * m] != issue[:3 * m]:
            raise AssertionError("a stationary contact changed before first activation")
        result = (None, None, None) if i < 0 else (
            b.timer(i), b.timer(n + i), b.timer(n + i) + 1)
        if (pulse, receipt, alarm) != result:
            raise AssertionError(("wrong first hits", pulse, receipt, alarm, result))
        if mask.count("1") <= 1 and halt != ("cycle" if i < 0 else 10 * n + 3 * i + 4):
            raise AssertionError(("incorrect source endpoint", halt))
    else:
        t = b.timer(n + edit)
        positive = mask[edit] == "0"
        if received[3 * edit:3 * edit + 3] != ("110" if positive else "100"):
            raise AssertionError("the changed letter was lost")
        for got, due in ((receipt, t), (alarm, t + 1)):
            if positive and got != due or not positive and got is not None and got <= due:
                raise AssertionError(("edited first hit", got, due, positive))
    return Trace(initial, appendants, mask, received, pulse, receipt, alarm, halt, cols, flip)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--parallel", action="store_true")
    parser.add_argument("--edit", type=int, metavar="SLOT")
    parser.add_argument("--rung", type=int)
    args = parser.parse_args()
    b = board(args.bits, serial=not args.parallel)
    t = replay(b, edit=args.edit, rung=args.rung)
    print("nominal CTS", sent(t.mask), "endpoint", t.source_halt)
    print("local reads", t.initial, "local writes", t.appendants)
    if t.intervention:
        tick, site = t.intervention
        print("flip after tick", tick, "site", site)
        print("edited target", t.receiver[3 * args.edit:3 * args.edit + 3])
    else:
        k = t.mask.find("1")
        if k >= 0:
            print("sender rank", 3 * k + 2, "generated rank", 3 * (b.n + k) + 1)
        print("stationary letters", t.receiver if k < 0 else t.receiver[:3 * (k + 1)])
    print("first 11 at sites", b.station + 2, "and 2", t.sender_11, t.receiver_11)
    print("first 00 at site 0", t.alarm_00)
