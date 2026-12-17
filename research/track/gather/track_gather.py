"""A common low input ray and one capture date per Track width.

The Track test checks exact arithmetic bounds. The separate rank-seven
example evolves four ordinary Rule 30 rows with the accelerated runner.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Program
from research.track.study_return.track_return import body, check, height
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk


def triple(read, depth):
    """Locate 001 in an antiperiodic word. Both searches are logarithmic."""
    if depth < 1 or read(0) != 0:
        raise ValueError("expected a low start and even half-period")
    half = 1 << depth
    if read(half) != 1:
        raise ValueError("missing opposite endpoint")
    i = 0
    for d in reversed(range(depth)):
        j = i+(1 << d)
        if read(j) == j % 2:
            i = j
    if read(i):
        i += half
    end = i+half
    for d in reversed(range(depth)):
        j = i+(1 << d)
        if end <= j+1:
            continue
        if read(j):
            end = j
        elif read(j+1):
            end = j+1
        else:
            i = j
    if tuple(read(i+j) for j in range(3)) != (0, 0, 1):
        raise ValueError("waveform violated the half-turn law")
    return i


def schedule(word, extra=0):
    """Only the width affects this date. Check both possible earlier offsets."""
    h = height(word)
    if extra < 0:
        raise ValueError("negative full periods")
    k, _, d = check(word)
    rank, shift = 3*k+1, 24*(2 << h)+1
    period = 1 << (96+len(word))
    wait = (7 << shift)+((2**157+extra) << (rank+1))
    latest = d-(1 << (rank-1))+1+(1 << rank)
    if wait <= latest:
        raise AssertionError("capture overlaps probe")
    return rank, period, wait*period


def fixture(backend="auto"):
    """The two panels model two different fixed surrounding contexts."""
    table = Program(("0", "1"))
    tick = 14*256+2
    j, end = geometry(tick, 0)
    for code in (3, 7):
        seed = code << 127
        tap = (walk(seed, 128) ^ seed).bit_length()-1
        origin = seed >> tap
        offset = 2*triple(lambda i: walk(origin, 2*i) & 1, 6)
        trained = walk(origin, offset+256-(body("01")+1))
        lag = 1 if walk(trained, 65) & 1 else 129
        for word in ("01", "11"):
            states = list(table.states(word, 3))
            phase, tape = states[2]
            if phase or tape != ("1" if word == "01" else "01"):
                raise AssertionError("unexpected generated queue")
            initial = body(word)+1
            opening = ((body(tape)+1) << 6)-initial
            closing = ((body(states[3][1])+1) << 9)-initial
            probe = opening+lag
            if not opening < probe < min(closing, tick):
                raise AssertionError("probe outside command")
            x = install(walk(trained, initial), tick)
            windows = [(0, j-tick, 1), (probe, j-tick+probe, 1), (tick, j, 1)]
            engine, cells = sample(x, windows, backend)
            bit = str(1-int(tape[0]))
            if cells != ["0", bit, bit]:
                raise AssertionError("wrong contact history")
            alarm = first(x, "00000", end, backend, site=73, vertical=True)[1]
            if alarm != (end-252 if bit == "0" else None):
                raise AssertionError("wrong receiver outcome")
            yield engine, code, word, tape, lag, probe, tick, j, alarm


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    print("Track schedules only, no large Rule 30 evolution")
    for h in range(4):
        w = "0"*(5 << h)
        r, p, t = schedule(w)
        print("width", len(w), "rank", r, "period exponent", p.bit_length()-1,
              "capture bits", t.bit_length())
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Small fixture, backend, panel, input, generated, lag, probe, capture, site, first 00000")
    for row in fixture(args.backend):
        print(*row)


if __name__ == "__main__":
    main()
