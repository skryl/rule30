"""Replay the exact Siren commands and a separately shortened physical route.

The latter uses the real header and literal data pins, but substitutes
short scan and flight delays. It does not simulate the enormous launch.
"""
from argparse import ArgumentParser

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.uniform.queue_veto_uniform import DRIVE, backward
from research.general.rule30.rule30 import Program, Row, binary


PROGRAM = Target(Program(("", "1000", "0", "0001")), 0)
HEADER = "".join(target(PROGRAM).program.rules)
halves = (len(HEADER)+1)//2
RATE = 1 << (halves.bit_length()+halves)
BLANK, ONE, LOW, RECUR = "0000", "0100", "0010", "0001"


def source(label):
    """All input-dependent tiles depend on a single literal."""
    w = binary(label)
    first = "".join((LOW if x == "1" else BLANK)*2 for x in w)
    second = "".join((BLANK if x == "1" else LOW)*2 for x in w)
    saved = {"1": RECUR+LOW*16+BLANK*3, "0": LOW*2+ONE*4+LOW*2+BLANK*12}
    return LOW+first+ONE+second+LOW*(2*len(w)+3)+"".join(saved[x] for x in w)


def schedule(n, k):
    """Opening, first transmitted bit and local sender response."""
    if min(n, k) < 0:
        raise ValueError("nonnegative width and phase required")
    j = 512*n+112
    size = 1 << (16*(n+1))
    unit = RATE << j
    release = unit*(1+4*(size+1+k))
    return release-(9*n+10), release, release+4*unit+2


def replay(label):
    """Check every compiled command through the possible silent cycle."""
    w = binary(label)
    n = len(w)
    j = 512*n+112
    extent = 16*(n+1)
    size = 1 << extent
    odd = w.count("1") % 2
    stage = j+extent
    duration = 16*(w.count("1")+1)
    events = list(trace(PROGRAM, source(w), stage+duration))
    if len(events) != stage+duration+1:
        raise AssertionError("unexpected empty tape")
    if any(e.burst != (not odd and e.pop > j) for e in events):
        raise AssertionError("incorrect burst or missed flag")
    for i in range(2*n+3):
        a = 16*(4*n+2+i)+8
        before, after = events[a:a+2]
        if before.appendant != encode("0") or after.tape != before.tape[1:]+encode("0"):
            raise AssertionError("unproductive command")
    tape = encode(("0001" if odd else "1000")+"".join("000"+x for x in w))
    if events[j].tape != tape or events[j].appendant != ("" if odd else FLAG):
        raise AssertionError("generated data or emitted word")
    if odd and events[stage].tape != events[-1].tape:
        raise AssertionError("quiet branch did not restore")
    launch = RATE*age(j, tape)
    next_command = RATE*age(j+1, events[j+1].tape)
    for k in (0, 1, size//2, size):
        opening, release, trigger = schedule(n, k)
        if launch >= opening or not odd and trigger+72 >= next_command:
            raise AssertionError("misplaced response window")
        if (release-launch) % (RATE << (j+2)) != odd*(RATE << (j+1)):
            raise AssertionError("incorrect half-period phase")
    return launch


def reduced(label, backend="auto", *, header=HEADER, flight=20):
    """Shorten both delays and check both diagnostic rays with a real header."""
    w = binary(label)
    n = len(w)
    opening = 7*n+11
    release = opening+9*n+10
    date = release+flight+2
    links = date+1
    origin = 41*links+31
    offset = origin-date+2*flight+3
    floor = -41*(13-(PHASE+links-date) % 13)
    length = origin-date-floor-1+533
    goal = (wall(PHASE)*((length+532)//533))[:length-30][::-1]
    goal += f"{STOCK:030b}"[::-1]
    strip = backward(goal, (2, 1))+"011"
    corridor = backward(strip, (0,)*flight)+"0"*(2*flight)
    board = backward(corridor, (3,))
    for pin in reversed(w+"0"):
        board = backward(board, DRIVE)+f"{24652+128*int(pin):016b}"[::-1]
    moving = int(header[::-1], 2)
    drive = []
    for _ in range(opening):
        drive.append(moving & 3)
        moving ^= (moving >> 1 | moving >> 2)
    packet = backward(board+"1", drive)+header
    if packet[:533] != wall(0)[::-1]:
        raise AssertionError("wrong western exterior")
    row = Row(packet[533:], floor+1, wall(0), "0")
    expected = w.count("1") % 2
    due = date+72+129*links
    mode, hit = first(row, "01", due+3, backend)
    if hit != (None if expected else due):
        raise AssertionError(("clean report", w, hit, due))
    for pin in (None, -flight, 1-flight):
        t = release+(1-pin)//2 if pin is not None else 0
        flip = None if pin is None else (t, offset+t+pin)
        _, (control,) = sample(row, [(date, origin-30, 31)], backend, flip=flip)
        if int(control[::-1], 2) != STOCK+((expected if pin is None else 1) << 30):
            raise AssertionError(("local sender", w, pin))
    return mode, hit


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("word", nargs="?", default="101")
    word = args.parse_args().word
    print("launch bit length", replay(word).bit_length())
    print("short physical route", *reduced(word))
