"""A delayed noncanonical sample at fixed clock speed.

Large Track instances use exact source replay and integer bounds only.
A separate rank-seven example runs literal Rule 30 from the initial row.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Program
from research.track.sync.track_sync import body, check, encode, height
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk


def interval(word, extra=0):
    """Exact bounds on the unknown bisection result, in unscaled strobes."""
    h = height(word)
    if extra < 0:
        raise ValueError("negative full periods")
    i = 2 << h
    pair = tuple(word[:i]+s+word[i+1:] for s in "01")
    probes = tuple(check(w) for w in pair)
    origins = tuple(body(encode(w))+1 for w in pair)
    rank = 3*probes[0][0]+1
    shift = 24*i+1
    if origins[1]-origins[0] != 7 << shift:
        raise AssertionError("wrong X replacement increment")
    base = ((2**157+extra) << (rank+1))-origins[0]
    # shift is either 1 or 1+2^rank. Test is strictly below 2^depth.
    low, high = base+1, base+1+(8 << rank)
    if low % 2 or any(d >= low or d % 2 == 0 for _, _, d in probes):
        raise AssertionError("contact may overlap a canonical probe")
    return rank, rank-shift, low, high


def bisect(read, rank, jump, first_bit=0):
    """An antipodal bracket. Only the two endpoint colors are invariant."""
    if jump <= 0 or rank < 0 or first_bit not in (0, 1):
        raise ValueError("bad grid")
    depth = rank-((jump & -jump).bit_length()-1)
    if depth < 0:
        raise ValueError("both samples are on the same phase")
    start = 1+((read(1) ^ first_bit) << rank)
    if read(start) != first_bit or read(start+(jump << depth)) != 1-first_bit:
        raise ValueError("waveform does not satisfy the endpoint contract")
    for j in reversed(range(depth)):
        mid = start+(jump << j)
        if read(mid) == first_bit:
            start = mid
    return start


def fixture(backend="auto", diagnostics=False):
    """Two literal source writes, one period-one rank-seven probe rail.

    The two-bit table is replayed as a source. The little rail models
    its age and generated heads, without the full Track header.
    """
    seed = 3 << 127
    rank = 7
    tap = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    origin = seed >> tap
    # Increasing the first bit turns a physical high into a low here.
    offset = bisect(lambda s: walk(origin, s) & 1, rank, 2, 1)
    tick = offset+(10 << (rank+1))-(body("01")+1)
    j, end = geometry(tick, 0)
    table = Program(("1", "0"))
    for word in ("01", "11"):
        phase, tape = list(table.states(word, 2))[-1]
        if phase or tape != ("10" if word == "11" else "0"):
            raise AssertionError("wrong generated head")
        initial = body(word)+1
        probe = ((body(tape)+2) << 6)-initial
        pin = j-tick+probe
        x = install(walk(origin, initial), tick)
        bit = str(1-int(tape[0]))
        windows = [(probe, pin, 1), (tick, j, 1)]
        engine, cells = sample(x, windows, backend)
        if not probe < tick or cells != [bit, bit]:
            raise AssertionError("moving contact mismatch")
        cases = [("natural", None)]
        if diagnostics:
            cases.extend((("probe", (probe, pin)), ("contact", (tick, j))))
        for name, flip in cases:
            if name == "probe":
                late = sample(x, windows, backend, flip=flip)[1][1]
                if late == bit:
                    raise AssertionError("probe change did not reach the contact")
            alarm = first(x, "00000", end, backend, site=73, vertical=True, flip=flip)[1]
            if name != "probe":
                expected = end-252 if (bit == "0") ^ (name == "contact") else None
                if alarm != expected:
                    raise AssertionError("receiver mismatch")
            yield engine, word, tape, bit, probe, tick, j, name, alarm


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    arg.add_argument("--diagnostics", action="store_true")
    args = arg.parse_args()
    print("Raw Track with bounds only, no large Rule 30 evolution")
    for h in range(4):
        rank, depth, low, high = interval("0"*(5 << h))
        print("rank", rank, "bisections", depth, "capture bits",
              (low << 96).bit_length(), (high << 96).bit_length())
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Small fixture, backend, input, generated, pin, probe, capture, site, intervention, first 00000")
    for row in fixture(args.backend, args.diagnostics):
        print(*row)


if __name__ == "__main__":
    main()
