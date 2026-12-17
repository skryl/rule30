"""Check the Relay promotion, later physical write and stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.valve import forward_loom_valve as valve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def encode(word):
    """Move closure 33 ticks earlier, preserving the old patch boundaries."""
    d = valve.delay(max(0, len(word)-1))
    row = valve.encode(word, deadline=d-33)
    start = 9-valve.pad(d)
    padding = "".join(bit(38+i) for i in range(start, row.start))
    return Row(padding+row.data, start, row.left, row.right)


@dataclass(frozen=True)
class Record:
    backend: str
    diagnostic: str | None
    earlier: int
    promotion: int
    contact: int
    prior_sample: str
    before_edit: str
    after_edit: str
    first_alarm: int | None


def replay(word, diagnostic=None, backend="auto"):
    t = len(word)-1
    m = t//3-1
    if m < 0 or word[0] not in "01" or relay.tape(m, int(word[0])) != word:
        raise ValueError("expected one of the two nonempty Relay families")
    if diagnostic not in (None, "promotion", "memory") or diagnostic and word[0] == "0":
        raise ValueError("invalid single-change diagnostic")
    row = encode(word)
    j = 19*t-11
    contact = 11*j
    target = (t+12, 48+104*t)
    edit = {None: None, "promotion": target, "memory": (contact, 164)}[diagnostic]
    horizon = contact+720
    windows = [(u, 6, 9) for u in range(horizon+1)]
    windows += [(11*k, 163, 3) for k in range(j+1)]
    windows += [(11*k-1, 163, 3) for k in range(1, j+1)]
    windows.append((*target, 1))
    windows.sort()
    mode, samples = sample(row, windows, backend, flip=edit)
    raw = dict(zip(windows, samples, strict=True))
    if raw[(*target, 1)] != "0":
        raise AssertionError("incorrect promotion sample")
    for k in range(j):
        if raw[11*k, 163, 3] != "001":
            raise AssertionError(("earlier strobe", k))
        if k and raw[11*k-1, 163, 3] != "000":
            raise AssertionError(("earlier write", k))
    prior, at = raw[contact-1, 163, 3], raw[contact, 163, 3]
    marker = word[0] == "1" and diagnostic != "promotion"
    if (prior, at) != (("001", "011") if marker else ("000", "001")):
        raise AssertionError(("missed memory write", prior, at))
    # orbits.sample applies a single flip after sampling that tick.
    after = "001" if diagnostic == "memory" else at
    alarm = next((u for u in range(horizon+1) if raw[u, 6, 9] == "000010011"), None)
    if alarm != (contact+300 if marker and diagnostic is None else None):
        raise AssertionError(("unexpected alarm", alarm))
    return Record(mode, diagnostic, j, target[0], contact, prior, at, after, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("negative", replay(relay.tape(args.count, 0), backend=args.backend))
    for mode in (None, "promotion", "memory"):
        print("positive", replay(relay.tape(args.count, 1), mode, args.backend))
