"""Exact Rule 30 replay for the active (11,00) bank.

Each pair of input letters selects a literal record. The initial
calibration uses only length. The same orbit supplies the queued tape,
a subsequent pair of reads per nonempty slot, and two all-tick alarms.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, HEADER, MARKER, PIN, WORDS, calibration
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("11", "00"))
VERTICAL = "0001000"
PACKETS = (BLOCKS[0][:828], BLOCKS[1][:828])
LOWER = WORDS[0][-2:]+WORDS[0]*57
LO, HI = -13, 11


def pairs(word):
    word = binary(word)
    return tuple((word[i:i+2]+"0")[:2] for i in range(0, len(word), 2))


def record(a, b):
    return a+b+("1" if b == "0" else "0")+a*9+"0"*5


def labels(word):
    contents = pairs(word)
    return "000"*len(contents)+"".join(record(a, b) for a, b in contents)


def report(m):
    return 1224+14297*m


def deadline(m):
    return report(m)+170


def fresh(m):
    return 34*m+12


def first(m, i):
    return 221*m+14076*i+573


def ray(m, i):
    return -2-first(m, i)


def entry(m, i, previous):
    return 68+2142*m+12155*i+170*previous


def seed(word):
    """Compile using only input labels and the pair count."""
    bits = labels(word)
    d = deadline(len(bits)//20)
    data = "".join(PACKETS[int(b)] for b in bits[::-1])
    return Row(calibration(d)+LOWER+data+HEADER, -4*d-8, "10", WORDS[0])


def next_tape(word, phase=0):
    """Independent CTS reference. Called after the orbit has been observed."""
    for p, w in PROGRAM.states(word, len(word), phase):
        pass
    return p, w


def raw_slots(m, i, tick):
    j = ray(m, i)+tick
    return j, j-510


def occupied(triple):
    return triple[:2] if triple[2] == "1" else ""


def match(got, expected, what):
    if got != expected:
        raise AssertionError(f"{what}: got {got!r}, expected {expected!r}")


@dataclass(frozen=True)
class Trace:
    backend: str
    frames: tuple
    checks: dict

    def cells(self, tick, j, count=1):
        return self.frames[tick][j-LO:j-LO+count]

    def alarms(self):
        return [t for t in range(len(self.frames)) if self.cells(t, -12, 13) == MARKER]

    def temporal(self):
        text = "".join(f[0] for f in self.frames)
        return [i for i in range(len(text)) if text.startswith(VERTICAL, i)]

    def pending(self, m, tick):
        return "".join(occupied(self.checks[tick, j, 3]) for i in range(m)
                       for j in raw_slots(m, i, tick))

    def dates(self, m):
        return [s for i in range(m) for t in (first(m, i), first(m, i)+510)
                if self.cells(t, 0) == "1" for s in (t, t+6)]

    def heads(self, m):
        return "".join(self.cells(t, -2) for t in self.dates(m))

    def output(self, t, phase):
        if self.cells(t+6, 4) == "1":
            return ""
        return self.cells(t+6, 8 if phase else 6, 4)

    def second(self, m, phase):
        return "".join(self.output(first(m, i)+d, phase) for i in range(m) for d in (0, 510))


def capture(word, *, backend="auto", flips=(), extra=34):
    """Sample every tick at the fixed stations and all possible crossings.

    The requests depend on the length alone. Flips in diagnostic runs
    take effect after the samples of the designated tick.
    """
    if extra < 0:
        raise ValueError("negative extension")
    m = len(pairs(word))
    stop = deadline(m)+extra
    requests = [(t, LO, HI-LO+1) for t in range(stop+1)]
    for i in range(m):
        requests += [(34*i, ray(m, i)+34*i+16, 1),
                     (34*i+17, ray(m, i)-510+34*i+17+9, 1)]
        for tick in (12, fresh(m)):
            for j in raw_slots(m, i, tick):
                requests.append((tick, j, 3))
        for j in raw_slots(m, i, 12):
            requests.append((0, j, 3))
    for i in range(m+1):
        for previous in range(i+1):
            tick = entry(m, i, previous)
            requests.append((tick, 90-221*m-14076*i+tick, 13))
    requests.sort()
    name, rows = sample(seed(word), requests, backend, flips=flips)
    frames = []
    checks = {}
    for key, data in zip(requests, rows):
        if key[1:] == (LO, HI-LO+1):
            frames.append(data)
        else:
            checks[key] = data
    return Trace(name, tuple(frames), checks)


def verify(word, *, backend="auto", extra=34):
    """Check the source after one physical replay. No verdict is in the seed."""
    z = capture(word, backend=backend, extra=extra)
    contents = pairs(word)
    m, previous = len(contents), 0
    for i, (a, b) in enumerate(contents):
        j = ray(m, i)
        match(z.checks[34*i, j+34*i+16, 1], a, (i, "initial high"))
        match(z.checks[34*i+17, j-510+34*i+17+9, 1], b, (i, "initial low"))
        for k, expected in enumerate((a*3, "00"+b)):
            old = raw_slots(m, i, 12)[k]
            match(z.checks[0, old, 3], ("111", "010")[k], (i, k, "before"))
            for tick in (12, fresh(m)):
                q = raw_slots(m, i, tick)[k]
                match(z.checks[tick, q, 3], expected, (i, k, "written"))
            t = first(m, i)+510*k
            match(z.cells(t, -2, 3), expected, (i, k, "station"))
            match(z.cells(t+6, 4), str(1-int(expected[0])), (i, k, "return gate"))
            if t+6 >= entry(m, i, previous):
                raise AssertionError("active signal too early")
        t = entry(m, i, previous)
        match(z.checks[t, 90-221*m-14076*i+t, 13], MARKER, (i, "activation"))
        previous += int(a)
    t = entry(m, m, previous)
    match(z.checks[t, 90-221*m-14076*m+t, 13], MARKER, "terminal crossing")
    phase, a = next_tape(word)
    _, b = next_tape(a, phase)
    match(z.pending(m, 12), a, "first write")
    match(z.pending(m, fresh(m)), a, "pending word")
    match(z.heads(m), a, "stationary head sequence")
    match(z.second(m, phase), b, "second tape")
    match(next_tape(b, phase), (phase, b), "source return")
    if b:
        match(z.alarms(), [], "spatial silence")
        match(z.temporal(), [], "single-site silence")
    else:
        match(z.alarms()[:1], [report(m)], "first spatial hit")
        if report(m)+42 not in z.temporal():
            raise AssertionError("missed single-site report")
    return z


def diagnostic(word, index=0, *, backend="auto"):
    """Change one already written first letter. No further edits."""
    m = len(pairs(word))
    if not 0 <= index < len(word):
        raise ValueError("no such source letter")
    i, k = divmod(index, 2)
    t = first(m, i)+510*k
    d = fresh(m)
    j = d-t-2
    a = capture(word, backend=backend)
    b = capture(word, backend=backend, flips=[(d, j)])
    for time, site in ((t, -2), (t+6, 4)):
        match(a.cells(time, site) != b.cells(time, site), True, (time, "changed bit"))
        match(a.cells(time, site+1, HI-site), b.cells(time, site+1, HI-site),
              (time, "unchanged east"))
    return d, j, t, a, b


def material(pair, t):
    """Pending record at moving phase t. One blank packet supplies the seam."""
    body = "".join(PACKETS[int(b)] for b in record(*pair)[::-1])
    n = len(body)
    value = int((body+PACKETS[0])[::-1], 2)
    for _ in range(t % 17):
        value ^= (value >> 1) | (value >> 2)
    return f"{value % (1 << n):0{n}b}"[::-1]


def replace(word, index, *, after=False, backend="auto"):
    """A legal full-record intervention with the opposite source letter.

    With after=True the switch is just after the second local reaction,
    while the pending record is still intact ahead of the active pulse.
    """
    old = pairs(word)
    if not 0 <= index < len(word):
        raise ValueError("no such source letter")
    other = word[:index]+str(1-int(word[index]))+word[index+1:]
    i, m = index//2, len(old)
    t = first(m, i)+516 if after else fresh(m)
    j = 90-221*m-14076*(i+1)+t
    a, b = material(old[i], t), material(pairs(other)[i], t)
    _, raw = sample(seed(word), [(t, j, len(a))], backend)
    match(raw[0], a, "entire pending record")
    changes = [(t, j+k) for k, (x, y) in enumerate(zip(a, b)) if x != y]
    switched = capture(word, flips=changes, backend=backend)
    reference = capture(other, backend=backend)
    match(switched.frames[t+1:], reference.frames[t+1:], "substituted record future")
    return t, j, len(changes), switched, reference


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="011")
    p.add_argument("--backend", default="auto")
    p.add_argument("--flip", type=int, help="diagnose the slot for this zero-based input letter")
    p.add_argument("--replace", type=int, help="replace the full pending record for this letter")
    p.add_argument("--after", action="store_true", help="replace after both slot reactions")
    args = p.parse_args()
    m = len(pairs(args.word))
    if not PIN.is_file() and m:
        print("Using the reference inverse. Build hidden_tile_pin for faster installation.")
    z = verify(args.word, backend=args.backend)
    print(f"{z.backend} through tick {len(z.frames)-1}, input {args.word!r}")
    print(f"Pending at tick {fresh(m)}    {z.pending(m, fresh(m))!r}")
    print(f"Site −2 reads             {z.heads(m)!r} at {z.dates(m)}")
    print(f"Following tape           {z.second(m, len(args.word)%2)!r}")
    print(f"Spatial hits             {z.alarms()}")
    print(f"Site −13 word starts     {z.temporal()}")
    if args.flip is not None:
        d, j, t, a, b = diagnostic(args.word, args.flip, backend=args.backend)
        print(f"Flip site {j} at tick {d}. At {t} the port changes from "
              f"{a.cells(t,-2,3)} to {b.cells(t,-2,3)}.")
        print(f"Gate at {t+6} changes from {a.cells(t+6,4)} to {b.cells(t+6,4)}.")
    if args.replace is not None:
        t, j, size, b, _ = replace(args.word, args.replace, after=args.after, backend=args.backend)
        print(f"At tick {t}, change {size} cells in the record starting at {j}.")
        print(f"Later spatial hits       {[k for k in b.alarms() if k > t]}")
        print(f"Later site −13 starts    {[k for k in b.temporal() if k > t]}")


if __name__ == "__main__":
    main()
