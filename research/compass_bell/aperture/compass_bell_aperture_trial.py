"""Replay the five-rule aperture write, then a separate one-site diagnostic."""

from argparse import ArgumentParser

from research.compass_bell.aperture.compass_bell_aperture import PROGRAM, encode, payload
from research.general.orbits.orbits import sample


def compare(data, index, backend="auto"):
    """Compare one write slot, on or before the first active slot."""
    row = encode(data)
    if not 0 <= index < len(data) or "1" in data[:index]:
        raise ValueError("expected a slot up to and including the first one")
    i, n = index, len(data)
    b = data[i]
    site = 12*(n+1)+5
    read = 30*i+6
    write = read+6
    due = 6*(5*n+5*i+9)+1
    events = [(t, -2, 3) for t in range(due+4)]
    events += [(read, site, 4), (write, site, 1)]
    events.sort()
    name, answers = sample(row, events, backend)
    head, stored = (s for s in answers if len(s) != 3)
    if (head[0], head[-1], stored) != ("0", b, b):
        raise AssertionError((head, stored, b))
    source = list(PROGRAM.states(payload(data), 5*i+2))
    phase, tape = source[-2]
    if (phase, tape[0]) != (1, head[-1]):
        raise AssertionError((phase, tape, head))
    expected = tape[1:]+("00001" if stored == "1" else "")
    if source[-1] != (2, expected):
        raise AssertionError((source[-1], expected))

    def first(values):
        return next((t for t, r in enumerate(v for v in values if len(v) == 3)
                     if r == "101"), None)

    normal = first(answers)
    if (normal is not None and normal < due) or (normal == due) != (b == "1"):
        raise AssertionError((normal, b, due))
    _, diagnostic = sample(row, events, backend, flip=(write, site))
    changed = first(diagnostic)
    if changed != due + 3*int(b):
        raise AssertionError((changed, b, due))
    return name, site, read, write, due, normal, changed


def launches(data, backend="auto"):
    """Check the raw inputs on each six-tick boundary and the 01 alarm at every tick."""
    initial = payload(data)
    states = []
    source = None
    for j, (phase, tape) in enumerate(PROGRAM.states(initial, 10*len(data)+5)):
        marked = phase == 4 and tape.startswith("1")
        states.append(marked)
        if marked:
            source = j
            break
        if j == len(initial) and tape == initial:
            break
    row = encode(data)
    windows = [(t, -1, 3) for t in range(6*(len(states)-1)+2)]
    name, readings = sample(row, windows, backend)
    for j, marked in enumerate(states):
        contact = readings[6*j]
        result = readings[6*j+1]
        if contact[0] != "1" or (contact[1] == "0") != marked:
            raise AssertionError((j, marked, contact))
        if result[:2] != ("01" if marked else "00"):
            raise AssertionError((j, marked, result))
    hits = [t for t, bits in enumerate(readings) if bits[:2] == "01"]
    if hits != ([] if source is None else [6*source+1]):
        raise AssertionError((hits, source))
    if source is not None:
        pairs = [readings[6*source-d][1:] for d in (6, 3, 0)]
        if pairs != ["10", "01", "00"]:
            raise AssertionError((source, pairs))
    return name, source, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--zeros", type=int, default=30)
    parser.add_argument("--suffix", default="000")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for value in "01":
        word = "0"*args.zeros+value+args.suffix
        device, pin, start, end, tick, alarm, trial = compare(word, args.zeros, args.backend)
        print("slot", args.zeros, "bit", value, "runner", device)
        print("sender", pin, "read", start, "write", end, "due", tick)
        print("normal through", tick+3, alarm, "toggled", trial)
        print("launch step and 01 ticks", launches(word, args.backend)[1:])
