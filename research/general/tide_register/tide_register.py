"""Stationary, repeatedly writable Watch port with an external probe.

Flip flags are explicit diagnostic interventions after initialization.
The 22-tick silent cycle and the seven-cell trigger are independently
regenerated from the packed Rule 30 update and checked on physical rows.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.tide_watch.tide_watch import TONE, alarm, board, driven, states, trace

PORT = 33
REQUEST = "0010101"
DECODE = 0x5011511110111111
WRITES = (392, 414, 436)
PROBE = 451


def step_set(r, band, width):
    mask = (1 << width)-1
    return {driven(z | (b << width), r) & mask for z in band for b in (0, 1)}


def expanded():
    """Add all states after a site-33 low at phase 18."""
    bands = states()
    pending = {z ^ (1 << 27) for z in bands[18]}
    for t in range(18, 18+22):
        r = t % 22
        pending -= bands[r]
        if not pending:
            return bands
        bands[r].update(pending)
        pending = step_set(r, pending, 36)
    raise AssertionError("the port did not recover within one lap")


def fronts():
    """Force the first alarm from just the spatial contact pattern."""
    low = next(iter(states()[11])) % (1 << 27)
    band = {low | (int(REQUEST[::-1], 2) << 27)}
    width = 34
    for n in range(102):
        expect = int(TONE[(11+n) % 22]) if n < 101 else 1
        if any(z & 1 != expect for z in band):
            raise AssertionError(("wrong output", n, width, band))
        yield width, band
        band = step_set(11+n, band, width)
        while len(band) > 3:
            width -= 1
            band = {z % (1 << width) for z in band}


def decode(raw):
    return (DECODE >> int(raw[::-1], 2)) & 1


def check_trace(flips, date, backend, through=1024):
    name, samples = trace(board(1), max(through, date or 0), backend, flips)
    mismatch = next((i for i, v in enumerate(samples) if v != TONE[i % 22]), None)
    if alarm(samples) != date or mismatch != date:
        raise AssertionError((flips, date, alarm(samples), mismatch))
    return name


def replay(backend="auto"):
    for a, b, c, probe in product((0, 1), repeat=4):
        edits = [(t, PORT) for t, on in zip((*WRITES, PROBE), (a, b, c, probe)) if on]
        date = {(0, 0, 1): 552, (0, 1, 0): 618, (0, 1, 1): 552,
                (1, 0, 0): 596, (1, 0, 1): 640, (1, 1, 0): 552,
                (1, 1, 1): 552}.get((a, b, c)) if probe else None
        name = check_trace(edits, date, backend)
        _, raw = sample(board(1), [(t+1, PORT, 6) for t in WRITES], backend, flips=edits)
        if list(map(decode, raw)) != [1-a, 1-b, 1-c]:
            raise AssertionError(("bad readback", edits, raw))
        yield name, f"{a}{b}{c}", probe, date


def signal(lap, edits=(), backend="auto"):
    """Set sites 33 through 39 once, then use unmodified Rule 30."""
    t = 385+22*lap
    edits = [(s, i) for s, i in edits if s < t]
    _, (raw,) = sample(board(1), [(t, PORT, 7)], backend, flips=edits)
    change = [(t, PORT+j) for j, (a, b) in enumerate(zip(raw, REQUEST)) if a != b]
    name = check_trace(edits+change, t+101, backend)
    return name, t, raw, change


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("silent port states", sum(map(len, expanded())))
    print("packet states", sum(len(s) for w, s in fronts()))
    for name, prior, probe, date in replay(args.backend):
        print(name, prior, probe, date)
    print("single-cell trigger", signal(19, backend=args.backend))
