"""Physical equality by XOR, majority, XOR on independent literal pins.

Only the preparation and flight delays are shortened for replay.
The input table is the actual twenty-one-cell Bobbin header.
"""
from argparse import ArgumentParser

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.bobbin.queue_veto_bobbin import TABLE
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.uniform.queue_veto_uniform import DRIVE, backward
from research.general.rule30.rule30 import Row, binary


def drive(value, ticks):
    for _ in range(ticks):
        yield value & 3
        value ^= (value >> 1 | value >> 2)


def xor(board, a):
    return backward(board, DRIVE)+f"{24652+128*a:016b}"[::-1]


def vote(board, a, b):
    if not board.endswith("10"):
        raise AssertionError("majority continuation")
    block = 0x6013062C
    word = block+(a << 19)+(b << 22)
    return backward(board[:-2], tuple(drive(block, 15)))+f"{word:032b}"[::-1]


def short_row(u, v, flight=20):
    """The shortened installer reads one pin at a time."""
    u, v = binary(u), binary(v)
    if len(u) != len(v) or flight <= 0:
        raise ValueError("expected equal widths and positive flight")
    n = len(u)
    opening = 7*n+11
    release = opening+33*n+10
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
    board = xor(backward(corridor, (3,)), 0)
    for a, b in reversed(list(zip(map(int, u), map(int, v)))):
        board = xor(vote(xor(board, a), a, 1-b), a)
    packet = backward(board+"1", tuple(drive(int(TABLE[::-1], 2), opening)))+TABLE
    if packet[:533] != wall(0)[::-1]:
        raise AssertionError("wrong western exterior")
    return Row(packet[533:], floor+1, wall(0), "0"), offset, opening, release, origin


def short_check(u, v, backend="auto"):
    """Check actual Gate inputs, all intermediate outputs and the stationary report."""
    u, v = binary(u), binary(v)
    row, offset, opening, release, origin = short_row(u, v)
    date = release+22
    due = date+72+129*(date+1)
    windows, expected = [], []
    e = 1
    for i, (a, b) in enumerate(zip(map(int, u), map(int, v))):
        t = opening+33*i
        j = offset+opening+62*len(u)+16-29*i
        windows.extend(((t, j-9, 1), (t, j, 1),
                        (t+9, j-20, 1), (t+9, j-17, 1), (t+9, j-7, 1),
                        (t+24, j-31, 1), (t+24, j-22, 1), (t+33, j-29, 1)))
        expected.extend((a, e, a, 1-b, e ^ a, a))
        e &= int(a == b)
        expected.extend((e ^ a, e))
    windows.extend(((release, offset+release, 3), (date, origin-30, 31)))
    mode, values = sample(row, windows, backend)
    if list(map(int, values[:-2])) != expected:
        raise AssertionError(("intermediate signal", u, v))
    if values[-2] != ("001" if u == v else "100"):
        raise AssertionError(("leading bits", u, v, values[-2]))
    if int(values[-1][::-1], 2) != STOCK+(int(u != v) << 30):
        raise AssertionError("incorrect OR receiver")
    _, event = first(row, "01", due+3, backend)
    if event != (due if u == v else None):
        raise AssertionError(("wrong report", u, v))
    for pin in (-20, -19):
        t = release+(1-pin)//2
        flip = (t, offset+t+pin)
        _, (control,) = sample(row, [(date, origin-30, 31)], backend, flip=flip)
        if int(control[::-1], 2) != STOCK+(1 << 30):
            raise AssertionError(("failed veto", pin))
    return mode, event


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("u")
    parser.add_argument("v")
    args = parser.parse_args()
    print("short physical route", *short_check(args.u, args.v))
