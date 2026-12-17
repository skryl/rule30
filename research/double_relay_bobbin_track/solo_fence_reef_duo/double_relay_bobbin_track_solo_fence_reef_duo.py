"""Variable-length generated letters on independent period-15 carriers.

Pass any nonempty sequence of 0, 10 and 11. Each argument names a
sender by its appendant. The actual CTS input is one-hot triples.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.solo_fence_reef.double_relay_bobbin_track_solo_fence_reef import _panel, stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

CTS = Program(("0", "11", "10"))
SEND = {"0": "100", "11": "010", "10": "001"}
CUTS = {"head": (6, 11), "length": (24, -3), "payload": (36, -5)}


def parse(q, b):
    return q + b if q == "1" else "0"


def listen(column):
    """Observe each tick and stop after the first self-delimiting word."""
    last = None
    age = None
    for t, bit in enumerate(column):
        if age is None:
            if last == bit == "0":
                age = 0
            last = bit
        else:
            age += 1
            if age == 20:
                yield t, bit
                if bit == "0":
                    return
            elif age == 22:
                yield t, bit
                return


@dataclass(frozen=True)
class Bank:
    row: Row
    pins: tuple[str, ...]

    @property
    def n(self):
        return len(self.pins)

    @property
    def words(self):
        return tuple(parse(q, b) for q, b in self.pins)

    def origin(self, i):
        return 30 * self.n + 180 * self.n * i

    def anchor(self, i):
        return self.origin(i) - 3 - 30 * i

    def detector(self, i):
        return self.anchor(i) - 30 * self.n + 1

    @staticmethod
    def opening(i):
        return 6 + 60 * i

    def arrival(self, i):
        return self.opening(self.n + i)

    def contacts(self, i):
        t, d = self.opening(i), self.anchor(i)
        return ((t + 1, d + 10), (t + 6, d + 11), (t + 13, d + 6),
                (t + 24, d - 3), (t + 36, d - 5))


def bank(pins):
    """Each two-bit word independently sets the length and the payload."""
    pins = tuple(pins)
    if not pins or any(len(binary(bits)) != 2 for bits in pins):
        raise ValueError("expected one or more two-bit register inputs")
    n = len(pins)
    words = [0x4FA4 ^ (int(q) << 9) ^ (int(b) << 13) for q, b in pins]
    filler = stock(0, 180 * n - 15)
    return Bank(_panel(filler.join(f"{z:015b}"[::-1] for z in words), 30 * n), pins)


def encode(words):
    words = tuple(words)
    if not words or any(w not in SEND for w in words):
        raise ValueError("supply one or more of 0, 10 and 11")
    return bank(w.ljust(2, "0") for w in words)


def source(words):
    """Replay ordinary CTS steps, retaining the commands of the first two sweeps."""
    seed = "".join(SEND[w] for w in words)
    pending = "".join(words)
    states = list(CTS.states(seed, len(seed) + len(pending)))
    heads = "".join(s[:1] for _, s in states[len(seed):-1])
    if states[len(seed)][1] != pending or heads != pending:
        raise AssertionError("wrong first generated FIFO contents")
    return seed, heads


@dataclass(frozen=True)
class Trace:
    commands: tuple[str, ...]
    writes: tuple[str, ...]
    reported: tuple[str, ...]
    columns: tuple[str, ...]
    receipts: tuple[tuple[int, str], ...]
    control: tuple[int, int] | None


def replay(b, *, backend="auto", edit=None):
    """Run all slots on one exact cone. Optional edit=(index, stage)."""
    flip = None
    if edit is not None:
        i, stage = edit
        if i not in range(b.n) or stage not in CUTS or b.words[i] == "0":
            raise ValueError("choose a long packet and head, length or payload")
        t, d = CUTS[stage]
        flip = b.opening(i) + t, b.anchor(i) + d
    end = b.arrival(b.n - 1) + 22
    coords = {(t, b.detector(i)) for t in range(end + 1) for i in range(b.n)}
    for i in range(b.n):
        coords.update(b.contacts(i))
    points = sorted(coords)
    _, samples = sample(b.row, [(t, x, 1) for t, x in points], backend, flip=flip)
    raw = dict(zip(points, samples))
    # The orbit API samples before edits. The changed port is consumed after the flip.
    if flip is not None:
        raw[flip] = str(1 - int(raw[flip]))
    records = tuple("".join(raw[z] for z in b.contacts(i)) for i in range(b.n))
    columns = tuple("".join(raw[t, b.detector(i)] for t in range(end + 1)) for i in range(b.n))
    events = tuple(tuple(listen(c)) for c in columns)
    received = tuple("".join(bit for _, bit in stream) for stream in events)
    receipts = tuple(sorted(pair for stream in events for pair in stream))
    words = list(b.words)
    if edit is not None:
        i, stage = edit
        words[i] = "0" if stage == "length" else "1" + str(1 - int(words[i][1]))
    reads = words if edit is None or edit[1] == "head" else b.words
    seed, pending = source(reads)
    commands = tuple(row[:3] for row in records)
    writes = tuple(parse(row[3], row[4]) for row in records)
    if "".join(commands) != seed:
        raise AssertionError(("wrong one-hot command contacts", commands, seed))
    if writes != tuple(words) or any(row[3:] == "01" for row in records):
        raise AssertionError(("wrong gated payload", records, words))
    if received != writes or "".join(bit for _, bit in receipts) != "".join(words):
        raise AssertionError(("receivers disagree with writes", received, writes))
    if edit is None and "".join(received) != pending:
        raise AssertionError("incorrect CTS delivery")
    for i, (col, stream) in enumerate(zip(columns, events)):
        if col.find("00") + 1 != b.arrival(i):
            raise AssertionError(("incorrect first opening", i, col.find("00")))
        if tuple(t for t, _ in stream) != tuple(b.arrival(i) + 20 + 2 * j
                                               for j in range(len(words[i]))):
            raise AssertionError(("report timing", i, stream))
    return Trace(commands, writes, received, columns, receipts, flip)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="+")
    parser.add_argument("--edit", nargs=2, metavar=("SLOT", "STAGE"))
    args = parser.parse_args()
    b = encode(args.words)
    result = replay(b, edit=(int(args.edit[0]), args.edit[1]) if args.edit else None)
    print("commands", *result.commands)
    print("writes", *result.writes)
    print("columns", *(b.detector(i) for i in range(b.n)))
    print("reports", *result.reported)
    print("ticks", *(t for t, _ in result.receipts))
    if result.control:
        print("changed (tick, site)", result.control)
