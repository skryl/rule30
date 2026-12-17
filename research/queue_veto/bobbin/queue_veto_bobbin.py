"""Exact source checks for the Bobbin write sensor and a shortened Rule 30 replay."""
from argparse import ArgumentParser

from research.copper.twice.copper_twice import age
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, load
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.queue_veto.window.queue_veto_window import HEADER, reduced
from research.general.rule30.rule30 import binary


RATE = 1 << 16
TABLE = "".join(SOURCE.rules)
ITEM = {"0": "0"*10, "1": "0"+"1"*5+"0"*4}
TEST = "1"+"0"*20+"1"+"0"*10


def records(label):
    w = binary(label)
    prefix = "".join(ITEM[str(1-int(x))] for x in w)
    suffix = "".join(ITEM[x] for x in w)
    save = "".join(x+str(1-int(x)) for x in w)
    return prefix+TEST*(len(w)+1)+suffix+save+"0"*(199*len(w)+84)


def replay(label):
    """Run all ordinary tag commands through the selected write or skip."""
    w = binary(label)
    n = len(w)
    r = records(w)
    if len(r) != 253*n+116:
        raise AssertionError("record count")
    word = load(r)
    selected = 2560*n+1162
    size = 1 << (260*n+123)
    writes = 199*n+84
    first = 5*(54*n+32)+1
    checks = range(first, first+5*writes, 5)
    previous = None
    for i, (phase, tape) in enumerate(SOURCE.states(word, selected+1)):
        if not tape:
            raise AssertionError("early exhaustion")
        if i-1 in checks and (previous[0] != "1" or tape != previous[1:]+Y):
            raise AssertionError("missing earlier Y")
        if i == 10*len(r)+1:
            expected = "".join(X if digit == "1" else "0" for digit in r)
            if tape != expected:
                raise AssertionError("second generation")
        if i == selected:
            if phase != 2 or len(tape) != 260*n+123:
                raise AssertionError("selected phase or width")
            if (tape[0] == "0") != bool(w.count("1") % 2):
                raise AssertionError("parity decision")
            if tape[50*n+39:56*n+39] != "".join(X+"0" if b == "1" else "0"+X for b in w):
                raise AssertionError("generated label")
            launch = RATE*age(i, tape)
        if i == selected+1:
            if tape != previous[1:]+(X if previous[0] == "1" else ""):
                raise AssertionError("selected write")
            after = RATE*age(i, tape)
            unit = RATE << selected
            for k in (0, 1, size//2, size):
                release = unit*(1+4*(size+1+k))
                if launch >= release-9*(5*n+2)-10:
                    raise AssertionError("scan starts too early")
                if (release-launch) % (4*unit) != 2*unit*int(previous[0] == "0"):
                    raise AssertionError("wrong ray level")
                if previous[0] == "1" and release+4*unit+74 >= after:
                    raise AssertionError("overrun")
            return launch
        previous = tape
    raise AssertionError("source did not reach decision")


def short_route(label, backend="auto"):
    """Use the real eastern table and spacer. Compress only the two delays."""
    w = binary(label)
    labels = "".join(x*5 for x in w)+"00"
    m = len(labels)
    opening = 7*m+11
    width = 2*(9*m+10)+3-(16*(m+1)+1)
    # The old periodic header is rewound by the selector latency.
    goal = backward(HEADER, (0,)*(9*m+10)).ljust(width, "0")[:width]
    moving = int(TABLE[::-1], 2)
    drive = []
    for _ in range(opening):
        drive.append(moving & 3)
        moving ^= (moving >> 1 | moving >> 2)
    spacer = backward(goal, drive)
    return reduced(labels, backend, header=spacer+TABLE)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("word", nargs="?", default="01")
    word = args.parse_args().word
    print("launch bit length", replay(word).bit_length())
    print("short physical route", *short_route(word))
