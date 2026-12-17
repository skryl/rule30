"""Raw eight-rule replay and exact integers for the Return receiver calibration."""

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program


def encode(w):
    return "".join(("10000000", "01000000")[int(c)] for c in w)


def route(w):
    return "".join(("00100000", "00010000")[int(c)] for c in w)+"0000"


def table(p):
    return Program((route("0"), route("1"), encode("0"), encode("1"),
                    route("0"), route(p), "", ""))


def seed(q, h, b):
    return "0"*(2 << h)+str(b)+"0"*(((4*q+1) << h)-1)


def date(q, h):
    return 20*((2 << h)-1)*(4*q+3)


def trace(p, w):
    rules = table(p).rules
    tape = encode(w)
    k = 0
    while tape:
        yield k, tape
        tape = tape[1:]+(rules[k % 8] if tape[0] == "1" else "")
        k += 1
    yield k, tape


def window(p, q, h):
    period = Board(0, header(table(p))).P
    unit = 1 << (3*(date(q, h)+9)+1)
    x, y = ((launch(0, encode(seed(q, h, b)))+2*pow(period, -1, 33))*pow(unit, -1, 33) % 33
            for b in (0, 1))
    floor = (66 << (96*q+160))+66+x+33*(x % 2)
    if (y-x) % 33 % 2 == 0:
        floor -= 32
    return period, unit, floor


def receive(p, q, h, w):
    period, unit, floor = window(p, q, h)
    e = launch(0, encode(w))
    # Exhaust the whole 33-point window, independently of the closed form.
    (k,) = (k for k in range(floor, floor+33) if period*(unit*k-e) % 33 == 2)
    return period*(unit*k-e)//33, k % 2
