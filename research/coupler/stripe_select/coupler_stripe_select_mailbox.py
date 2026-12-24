"""A computed gate and three live data bits. Read only the original Rule 30 orbit."""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def initial(a, b, slots):
    """Write gate bits at 5,6. Slot k ends at -85-16k and holds 1 E D C."""
    def record(value):
        if value is None:
            return "0"*16
        c, d, e = value
        return "0"*12 + f"1{e}{d}{c}"

    west = "".join(record(slot) for slot in reversed(slots)) + "0"*84
    return Row(west + f"11010{a}{b}", -len(west))


def probe(row, scans, backend="auto"):
    """Find the first arrival from four rays. No access to the encoder."""
    trials = [41+8*k for k in range(scans)]
    windows = [(t, -6-t, 4) for t in trials]
    engine, values = sample(row, windows, backend)
    for t, word in zip(trials, values):
        if "1" in word:
            return engine, t
    return engine, None


def replay(a, b, slots, backend="auto"):
    row = initial(a, b, slots)
    engine, scan = probe(row, len(slots)+4, backend)
    k = next((i for i, slot in enumerate(slots) if slot is not None), None)
    expect = None if k is None else 41+8*k
    if scan != expect:
        raise AssertionError(("scan", k, scan))
    if scan is None:
        return engine, None

    # From the four-cell detection, follow two fixed delays.
    t = scan+16
    j = -3-2*scan
    windows = [(t-1, j+t-1, 3), (t, j+t-2, 5),
               (t+1, j+t-1, 4), (t+2, j+t+1, 2)]
    ports = (93, 105, 130, 134, 150, 162, 177, 188, 226, 294, 303, 335, 370)
    if k >= 416:
        windows[2:2] = [(t, port-t, 1) for port in ports]
    _, observed = sample(row, windows, backend)
    c, d, e = slots[k]
    q = (1-a) & b
    w = c ^ q
    old = e ^ (1-(d | c))
    target = old ^ (d | w)
    checks = [f"{1-c}0{1-q}", f"{old}{d}{w}1{q}",
              f"{target}{1-d}{1-w}0", f"{d ^ w}{w}"]
    if k >= 416:
        checks[2:2] = [str(q)]*len(ports)
    if list(observed) != checks:
        raise AssertionError(("record", k, a, b, c, d, e, checks, observed))
    return engine, (t, w, target, d ^ w)


def main():
    for k in (0, 1, 2, 64, 416, 8192):
        for a, b, c, d, e in product(range(2), repeat=5):
            engine, answer = replay(a, b, [None]*k+[(c, d, e), (1, 0, 1)])
        print(engine, "slot", k, "all 32 inputs passed, first write at", answer[0], flush=True)
    print("No occupied record, finite check", replay(0, 1, [None]*8193))


if __name__ == "__main__":
    main()
