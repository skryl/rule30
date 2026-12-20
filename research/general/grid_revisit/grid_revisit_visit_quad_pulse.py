"""A physical countdown, four-bit register, then a fresh carry marker.

Replay the smallest member of the finite-input family. The count pays for
two full register operations. All probes use the same raw orbit. A diagnostic
edit, if requested, changes exactly one cell after the second operation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_quad as quad
from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SLOTS = 5462
PORT = 16 + 56*SLOTS
DATE = 2*reg.PERIOD + 8
TRACES = ("20020201222", "200212200020")
PROFILES = {
    "switch": (74, 0x200ACB373D98C2F1555,
               "2222212121200121200212212002121222121220001220"
               "12202122212012202002120202122202121220212122202121",
               "10000", 4),
    "and": (30, 0xF1477BE, "0212122120020202012212122120012122121212120020201220122012",
            "00010000", 7),
    "full": (82, 0xFC6D04F248E4F1C8B3C7,
             "0212020212222021201212212121212122000202012222201220012201220122002120202122220212020012120",
             "1010000", 6),
}


def _field(records):
    return "".join((f"{0x3e28:014b}" if b == "0" else f"{0xf8ba8:020b}")[::-1]
                   for b in records)


def unscan(trits, final):
    """Preimage of the specified finite prefix for a known incoming drive.

    Both strings are chronological or in increasing ray order, respectively.
    Each large integer holds the trajectory of one ray with early ticks low.
    Prefix parity recovers the full trajectory by doubling the distance
    combined at each step. The unknown incoming marker is never used.
    """
    if not trits:
        return final
    n = len(trits)
    mask = (1 << n)-1
    low = int("".join("0" if t == "0" else "1" for t in reversed(trits)), 2)
    near = int("".join("1" if t == "2" else "0" for t in reversed(trits)), 2)
    far = low
    result = []
    for target in final:
        changes = near | far
        initial = int(target) ^ (changes.bit_count() & 1)
        result.append(str(initial))
        j = 1
        while j < n:
            changes ^= (changes << j) & mask
            j *= 2
        far, near = near, ((changes << 1) & mask) ^ (mask if initial else 0)
    return "".join(result)


def board(b, c, suffix="", kind="full"):
    """Desired terminal stock in increasing ray order."""
    if kind not in PROFILES or (kind == "and" and c != 0) or set(suffix)-{"0", "1"}:
        raise ValueError("expected switch, full or and (with C=0) and a binary suffix")
    length, word, prior, finish, delay = PROFILES[kind]
    register = quad.install(2, b, c, 1, 0).data[::-1]
    field = _field(finish) + unscan(visit.Q*delay, suffix)
    return register + f"{word:0{length}b}"[::-1] + unscan(prior, field)


@lru_cache(maxsize=32)
def program(b, c, suffix="", kind="full"):
    """The same western strip for either incoming marker H."""
    return unscan(visit.Q*16384+visit.Q[:8], board(b, c, suffix, kind))


def deck(b, c, h, suffix="", kind="full"):
    """Finite nonblank region on zero exteriors. H is a single cell at site -9."""
    if h not in (0, 1):
        raise ValueError("expected binary H")
    header = 0xF67F if h else 0xF47F
    word = program(b, c, suffix, kind)[::-1] + f"{0x3e28:014b}"*(4*SLOTS) + f"{header:016b}"
    return Row(word, 1-len(word))


@dataclass(frozen=True)
class Report:
    registers: tuple[tuple[int, str], ...]
    contacts: str
    tick: int
    marker: int
    trace: str
    suffix: str
    readings: str = ""


def replay(b=1, c=0, h=1, suffix="01101", *, kind="full", flip=None, stations=0, backend="auto"):
    """Sample the three live words, three consecutive contacts, and released marker."""
    if stations < 0 or stations and kind != "switch":
        raise ValueError("stations require the switch receiver and a nonnegative count")
    if stations:
        # The moving cone only needs a finite prefix of the infinite periodic gain field.
        suffix = _field("0100100000")*stations + "0" + suffix
    row = deck(b, c, h, suffix, kind)
    length, _, prior, finish, delay = PROFILES[kind]
    cut = PORT + 42 + length + len(_field(finish))
    stop = DATE + len(prior) + 12*delay
    windows = [(t, t-PORT-41, 9) for t in (8, DATE-reg.PERIOD, DATE)]
    windows += [(DATE+45+j, DATE+45-PORT-37-j, 1) for j in range(3)]
    if suffix:
        windows.append((stop, stop-cut-len(suffix)+1, len(suffix)))
    windows += [(t, t-cut+1, 2) for t in range(stop, stop+12)]
    for j in range(1, stations+1):
        t = stop+96*j+9
        windows.append((t, t-cut-152*j, 1))
    if flip not in (None, "b", "c", "y") or (kind == "and" and flip == "c") or (
            flip == "y" and kind != "switch"):
        raise ValueError("choose b, c (except and), or the computed y (switch only)")
    flips = [] if flip is None else [(DATE, DATE-PORT-(38 if flip == "b" else 39))]
    if flip == "y":
        flips = [(DATE+46, DATE+46-PORT-39)]
    engine, words = sample(row, windows, backend, flips=flips)
    regs = tuple((reg.read(w[4:]), w[3::-1]) for w in words[:3])
    first = 6+int(bool(suffix))
    emitted = "".join(str(min(2, int(w, 2))) for w in words[first:first+12])
    values = [i for i, prefix in enumerate(TRACES) if emitted.startswith(prefix)]
    if len(values) != 1:
        raise RuntimeError(f"unexpected raw field trace {emitted}")
    return engine, Report(regs, "".join(words[3:6]), stop, values[0], emitted,
                          words[6][::-1][152*stations+int(bool(stations)):] if suffix else "",
                          "".join(words[first+12:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=tuple(PROFILES), default="full")
    parser.add_argument("--operand", metavar="BCH", default="101")
    parser.add_argument("--suffix", default="01101")
    parser.add_argument("--flip", choices=("b", "c", "y"))
    parser.add_argument("--stations", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.operand) != 3 or set(args.operand)-{"0", "1"}:
        parser.error("supply three bits in order BCH")
    engine, result = replay(*map(int, args.operand), suffix=args.suffix,
                            kind=args.kind, flip=args.flip, stations=args.stations, backend=args.backend)
    print("runner", engine)
    for i, (k, data) in enumerate(result.registers):
        print(f"tick {8+i*reg.PERIOD:>7}   K {k:03b}   BCDE {data}")
    if args.flip:
        print("    invert", args.flip.upper(), "after sampling at tick",
              DATE + (46 if args.flip == "y" else 0))
    print("consecutive contacts", result.contacts)
    print("released at", result.tick, "marker", result.marker, "raw", result.trace,
          "next operand", result.suffix)
    if args.stations:
        print("zero tests on later gain stages", result.readings)


if __name__ == "__main__":
    main()
