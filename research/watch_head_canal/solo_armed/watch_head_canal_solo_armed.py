"""Rearming Rule 30 sender with an eleven-tick moving interface."""
from argparse import ArgumentParser
from collections import Counter

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, strip, WEST_TAIL
from research.general.rule30.rule30 import Row, binary

A, B, LOCKED = 0x2a9c7f2a, 0xea9c7f2a, 0xaa9c7f2a
C, D, F = 0x9e9c7f2a, 0xde9c7f2a, 0x5e9c7f2a
NAMES = {A: "A", B: "B", LOCKED: "-", C: "C", D: "D", F: "F"}
SEED = 0xb8966d2622082749ab922548e331f0a5998b510484705e27b39406669ae540e2a9c7f2a
CASES = {"late": SEED, "early": SEED ^ (1 << 87), "quiet": SEED ^ (1 << 100)}


def hop(w, suffix):
    """All twelve bits that can influence a 32-bit successor."""
    if w not in (A, B) or not 0 <= suffix < 4096:
        raise ValueError("expected a live word and twelve eastern bits")
    z = 0xc2ce6 | (w << 22) | (suffix << 54)
    for _ in range(11):
        z ^= (z >> 1) | (z >> 2)
    if z & 4095 != 0x30b:
        raise AssertionError("lost the western strip")
    return z >> 12 & 0xffffffff


def options(w):
    return Counter(NAMES[hop(w, s)] for s in range(4096))


def replay(case="late", site=137, suffix="", backend="auto", veto=False):
    """Return active states, tick-198 pin where relevant, and first mismatch."""
    if site < 137 or case not in CASES or (veto and case != "late"):
        raise ValueError("use a site ≥137 and veto only the late launch")
    row = Row(bits(CASES[case], 284)+binary(suffix), site, WEST_TAIL)
    stop = 231+142+65*((site+22)//19+1)
    tests = []
    for tick in range(stop+1):
        tests.append((tick, 0, 1))
        if tick <= 231 and tick % 11 == 0:
            tests.append((tick, site+tick//11, 44))
    engine, raw = sample(row, tests, backend, flip=(198, site+51) if veto else None)
    trace = "".join(data for data in raw if len(data) == 1)
    alarm = next((i for i in range(137, len(trace)) if trace[i] != trace[i-137]), None)
    records = [data for data in raw if len(data) == 44]
    path = ""
    for u, data in enumerate(records):
        label = NAMES[int(data[:32][::-1], 2)]
        path += label
        if label not in ("A", "B"):
            break
    expected = "-" if veto or case == "quiet" else ("C" if case == "early" else "F")
    if path[-1] != expected or (alarm is None) != (expected == "-"):
        raise AssertionError((path, alarm))
    pin = None if case == "early" else int(records[18][33])
    return engine, path, pin, alarm


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--site", type=int, default=137)
    arg.add_argument("--suffix", default="")
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    for w in (A, B):
        print(NAMES[w], dict(options(w)))
    print("case, backend, states, pin at tick 198, first clock failure")
    for name in CASES:
        print(name, *replay(name, args.site, args.suffix, args.backend))
    print("veto", *replay("late", args.site, args.suffix, args.backend, True))


if __name__ == "__main__":
    main()
