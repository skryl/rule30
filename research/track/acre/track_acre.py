"""Replay simultaneous writes and delayed command reads for P=11 in Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.compass_bell_seven_sound.relay.compass_bell_aperture_seven_sound_relay import (
    COLUMNS,
    geometry,
    patch,
)
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track.kiln.track_kiln import source
from research.track.ribbon.track_ribbon import BANKS
from research.track.signal.track_signal import table


# (Age from the reference row, offset from the east-moving diagonal).
# Installed time is age minus one. All 40 sites are distinct.
WRITE = (
    ((2, 0), (3, 0), (2, 3), (2, 10), (2, 13), (2, 14), (2, 15), (2, 17)),
    ((2, 24), (5, 0), (2, 26), (2, 27), (3, 2), (3, 5), (3, 9), (3, 13)),
    ((6, 10), (6, 16), (6, 0), (7, 0), (6, 20), (6, 21), (6, 26), (6, 27),
     (6, 32), (7, 2), (7, 6), (7, 7)),
    ((7, 8), (7, 9), (7, 12), (9, 0), (7, 13), (7, 14), (7, 15), (7, 17),
     (7, 18), (7, 22), (7, 30), (7, 31)),
)
READ = BANKS[-1]


def plates(i, p):
    """Complete X and Y slots at common ticks 40 and 44."""
    q = p+37
    x0 = (3, int(i == 0), 4, 11, 12, 15, 20, 21)
    x1 = (22, 2, 25, 26, 28, 37, 38, 39)
    y0 = (4, 9, 2, 0, 13, 17, 23, 27, 29, 32, 34, 37)
    y1 = (39, 40, 43, 3, 47, 52, 53, 54, 55, 58, 64, 67)
    return tuple(tuple((40, q+j) for j in bank) for bank in (x0, x1)) + tuple(
        tuple((44, q+4+j) for j in bank) for bank in (y0, y1))


def wires(i, p, stage):
    """Three signal locations, east to west."""
    t = {"X": 40, "Y": 44}[stage]
    z = p+t-3
    return ((t, z+3), (t, z+2), (t, z+int(i == 0 and stage == "X")))


def permutation(i, triple):
    """First-group and periodic truth tables in the physical wire order."""
    a, b, c = map(int, binary(triple))
    return f"{1-a}{1-b}{c ^ int(bool((a and b) or (i == 0 and not a and not b)))}"


def index(i):
    if i < 0:
        raise ValueError("expected a nonnegative index")
    if i < 2:
        return (1, 58)[i]
    return 58+97904*13**(i-2)


def size(m):
    return (index(m-1)+2 if m else 0)+6*m+2


def payload(w):
    """Every source group has its useful bit at index 2. All others are zero."""
    return "".join("00"+x+"0" for x in binary(w))+"0"


def controls(w):
    bits = ["0"]*size(len(binary(w)))
    for i, x in enumerate(w):
        bits[index(i):index(i)+2] = [x, "1"]
    return "".join(bits)


def sites(m):
    """Positive input, read time and gate site for each useful bit."""
    n = size(m)
    return tuple((13419+8085*n-285*index(i), 195*index(i)-1,
                  13418+8085*n-90*index(i)) for i in range(m))


def reference(w, backend="auto"):
    """For comparison only. The mixed input installation uses two pure templates."""
    v = controls(w)+"1"
    rig = geometry(len(v))
    data = f"{patch(1, v, backend):0{rig.width}b}"[::-1]
    row = Row(data, 1, "".join(str(x & 1) for x in COLUMNS))
    _, (low, body) = sample(row, [(275, -532, 533), (275, 1, rig.width+275)], backend)
    return Row(body, 1, low[::-1])


@lru_cache(maxsize=8)
def templates(m, backend="auto"):
    """These two templates can be prepared before receiving the input."""
    return tuple(reference(b*m, backend) for b in "01")


def install(w, backend="auto"):
    m = len(binary(w))
    zero, one = templates(m, backend)
    if zero.left != one.left or len(zero.data) != len(one.data):
        raise AssertionError("template tails or lengths depend on the input")
    out = bytearray(zero.data, "ascii")
    plan = sites(m)
    for i, (p, _, _) in enumerate(plan):
        lo = plan[i+1][0] if i+1 < m else 0
        if w[i] == "1":
            out[lo:p] = one.data[lo:p].encode("ascii")
        if out[p-1] != ord(w[i]):
            raise AssertionError("incorrect signed input")
    return Row(out.decode("ascii"), 1, zero.left)


@dataclass(frozen=True)
class Trace:
    backend: str
    change: tuple[int, int] | None
    records: tuple[tuple[str, ...], ...]
    tapes: tuple[str, str, str]
    incoming: str
    outgoing: str
    delivered: str
    release: int
    through: int | None
    hit: int | None


def contacts(m):
    rig = geometry(size(m)+1)
    points = {(rig.release-275, rig.gate)}
    for i, (p, t, z) in enumerate(sites(m)):
        points.add((0, p))
        for bank in plates(i, p):
            points.update(bank)
        points.update((d-1, p+d-1+j) for bank in WRITE for d, j in bank)
        points.update(((t, z), (t, z+5), (t+2, z+2), (t+6, z+1)))
        points.update((t+d, z+j) for d, j in READ)
    return sorted(points)


def compare(w, tapes, erase):
    """Check the three tapes against literal CTS steps after collecting every cell."""
    visits = list(source(payload(w), 6, "11"))
    x, y, out = (item[2] for item in visits[4:])
    if erase is not None:
        # The single-cell edit happens at delivery. Compare output with a
        # shortened Y tape from which just the extra record has been deleted.
        j = 12*(erase+w[:erase].count("1")+1)
        if y[j:j+12] != "000100000000":
            raise AssertionError("missing Y1 at requested post-write deletion")
        cut = y[:j]+y[j+12:]
        for _, out in Program(table("11")).states(cut, len(cut), visits[5][1]):
            pass
    if tapes != (x, y, out):
        raise AssertionError(("mismatched source tapes", tapes, x, y, out))


def replay(w, *, backend="auto", erase=None, alarm=False):
    """The ordinary orbit has no edits. A diagnostic changes the receiver once."""
    if erase is not None and (not 0 <= erase < len(w) or w[erase] != "1"
                              or w[:erase].count("0") % 2 != 1):
        raise ValueError("the delivery deletion requires a one and odd incoming length")
    row = install(w, backend)
    m = len(w)
    rig = geometry(size(m)+1)
    schedule = sites(m)
    points = contacts(m)
    flip = None if erase is None else schedule[erase][1:]
    name, samples = sample(row, [(t, z, 1) for t, z in points], backend, flip=flip)
    raw = dict(zip(points, samples, strict=True))
    if flip is not None:
        if raw[flip] != "1":
            raise AssertionError("delivery contact already low")
        raw[flip] = "0"  # sample returns the pre-edit bit on the changed tick
    records = []
    for i, (p, t, z) in enumerate(schedule):
        issued = tuple("".join(raw[point] for point in bank) for bank in plates(i, p))
        previous = tuple("".join(raw[d-1, p+d-1+j] for d, j in bank) for bank in WRITE)
        if issued != previous:
            raise AssertionError(("earlier write disagrees with simultaneous snapshots", i))
        produced = "".join(raw[t+d, z+j] for d, j in READ)
        records.append((*issued, produced))
    x = "".join(b for r in records for b in r[:2] if "1" in b)
    y = "".join(b for r in records for b in r[2:4] if "1" in b)
    out = "".join(r[4] for r in records if "1" in r[4])
    tapes = x, y, out
    compare(w, tapes, erase)
    incoming = "".join(raw[t, z+5] for _, t, z in schedule)
    outgoing = "".join(raw[t+6, z+1] for _, t, z in schedule)
    delivered = "".join(raw[t, z] for _, t, z in schedule)
    phase = 0
    for i, (p, t, z) in enumerate(schedule):
        if raw[0, p] != w[i] or raw[4, p+4] != w[i] or raw[8, p+8] != w[i]:
            raise AssertionError(("missing simultaneous copy", i))
        if raw[t+2, z+2] != delivered[i] or int(delivered[i]) != int(w[i]) ^ (i == erase):
            raise AssertionError(("wrong delivery", i))
        if int(incoming[i]) != phase:
            raise AssertionError(("incoming phase", i))
        phase ^= (sum("1" in b for b in records[i][2:4]) - (i == erase)) % 2
        if int(outgoing[i]) != phase:
            raise AssertionError(("outgoing phase", i))
    release = int(raw[rig.release-275, rig.gate])
    if release != 1-phase:
        raise AssertionError("unexpected release gate")
    through = hit = None
    if alarm:
        through = rig.error-275
        _, hit = first(row, "0010", through, backend, site=-3, flip=flip)
        if hit != (through if release else None):
            raise AssertionError(("unexpected fixed-site detection", through, hit, release))
    return Trace(name, flip, tuple(records), tapes, incoming, outgoing, delivered, release, through, hit)


def early_flip(w, i, backend="auto"):
    """Diagnostic only. A lone edit at tick 8 need not preserve the receiver."""
    row = install(w, backend)
    schedule = sites(len(w))
    p, t, z = schedule[i]
    rig = geometry(size(len(w))+1)
    windows = []
    for _, c, k in schedule:
        windows.extend(((c, k, 1), (c+2, k+2, 1)))
    windows.append((rig.release-275, rig.gate, 1))
    _, data = sample(row, windows, backend, flip=(8, p+8))
    if data[2*i] == w[i] or data[2*i] != data[2*i+1]:
        raise AssertionError(("wrong edited command", i))
    return "".join(data[:-1:2]), "".join(data[1:-1:2]), data[-1]


@dataclass(frozen=True)
class Joint:
    y: tuple[str, ...]
    readout: tuple[str, ...]
    changed: tuple[tuple[int, int], ...]


def joint(w, stage, assignments, backend="auto"):
    """Overwrite any subset of 3m X or Y signal cells in one raw step.

    This is a diagnostic. No later site is edited. Off the legal
    alphabet, interpret the probes only as raw bits.
    """
    if stage not in ("X", "Y") or not w or len(w) != len(assignments):
        raise ValueError("expected X or Y and one assignment per group")
    if any(len(binary(word)) != 3 for word in assignments):
        raise ValueError("expected three bits per assignment")
    row = install(w, backend)
    points = set()
    changes = []
    targets = {}
    for i, (p, t, z) in enumerate(sites(len(w))):
        old = ("100", "011")[int(w[i])] if stage == "X" else ("010", "101")[int(w[i])]
        addresses = wires(i, p, stage)
        targets.update(zip(addresses, old, strict=True))
        changes.extend(pair for pair, a, b in zip(addresses, old, assignments[i], strict=True)
                       if a != b)
        for bank in plates(i, p):
            points.update(bank)
        points.update(((t, z), (t+3, z+2), (t+3, z), (t+3, z+1)))
    ordered = sorted(points)
    _, samples = sample(row, [(t, k, 1) for t, k in ordered], backend, flips=changes)
    raw = dict(zip(ordered, samples, strict=True))
    for point, bit in targets.items():
        if raw[point] != bit:
            raise AssertionError(("bad pre-edit bit", point))
    for point in changes:
        raw[point] = str(1-int(raw[point]))
    received, readout = [], []
    for i, (p, t, z) in enumerate(sites(len(w))):
        y = "".join(raw[j] for j in wires(i, p, "Y"))
        expected = permutation(i, assignments[i]) if stage == "X" else assignments[i]
        if y != expected:
            raise AssertionError(("incorrect Y triple", i, y, expected))
        signal_sites = set(wires(i, p, "X")+wires(i, p, "Y"))
        for bank in plates(i, p):
            if any(raw[j] != "0" for j in bank if j not in signal_sites):
                raise AssertionError("a physical plate padding site changed")
        received.append(y)
        readout.append(raw[t, z]+raw[t+3, z+2]+raw[t+3, z]+raw[t+3, z+1])
    return Joint(tuple(received), tuple(readout), tuple(changes))


def ranks(w, stage, backend="auto"):
    """Exhaust the 8^m interventions. Report three cardinalities."""
    if stage not in ("X", "Y"):
        raise ValueError("expected stage X or Y")
    if not w:
        return 1, 1, 1
    ys, outputs, hot = set(), set(), set()
    for assignments in product((f"{j:03b}" for j in range(8)), repeat=len(w)):
        q = joint(w, stage, assignments, backend)
        ys.add(q.y)
        outputs.add(q.readout)
        hot.add(tuple(bits[:3] for bits in q.readout))
    expected = 8**len(w)
    if len(ys) != expected or len(outputs) != expected:
        raise AssertionError("lost a signal")
    if stage == "Y" and len(hot) != expected:
        raise AssertionError("lost a Y signal in the three active read channels")
    return len(ys), len(outputs), len(hot)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="the useful letters, in source order")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--erase", type=int, help="zero-based diagnostic deletion at delivery")
    parser.add_argument("--alarm", action="store_true", help="scan sites -3..0 at every tick")
    parser.add_argument("--compare", action="store_true", help="compare the complete finite input patch")
    parser.add_argument("--early", type=int, help="separate tick-eight single-bit diagnostic")
    parser.add_argument("--large", action="store_true", help="allow exponentially spaced boards")
    parser.add_argument("--ranks", action="store_true", help="compare all 8^m assignments per stage")
    args = parser.parse_args()
    m = len(binary(args.word))
    if m > 2 and not args.large:
        parser.error(f"width {13556+8085*size(m):,} cells. Use --large on a suitable host.")
    if args.compare and install(args.word, args.backend) != reference(args.word, args.backend):
        raise AssertionError("template splice differs from the reference preparation")
    trace = replay(args.word, backend=args.backend, erase=args.erase, alarm=args.alarm)
    print(trace.backend, "ordinary orbit" if trace.change is None else f"delivery edit {trace.change}")
    print("useful", args.word, "source", payload(args.word), "width", 13556+8085*size(m))
    print("all X positions at tick 40, all Y positions at tick 44")
    print("input    read     gate     X        extra    Y            extra        output")
    for (p, t, z), banks in zip(sites(m), trace.records, strict=True):
        print(f"{p:8} {t:8} {z:8}", *banks)
    print("delivered", trace.delivered, "phase", trace.incoming, trace.outgoing, "release", trace.release)
    print("tape lengths", tuple(map(len, trace.tapes)))
    if args.alarm:
        print("first 0010 through", trace.through, "=", trace.hit)
    if args.early is not None:
        print("separate early edit, deliveries, copies and release", early_flip(args.word, args.early, args.backend))
    if args.ranks:
        for name in ("X", "Y"):
            print(name, "distinct Y, full readout, active readout", ranks(args.word, name, args.backend))
