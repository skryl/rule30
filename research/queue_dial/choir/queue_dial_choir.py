"""Literal timed headers and a launch veto on the Mark family.

Run the unshortened integer calendar and source independently. For raw
Rule 30 replay use a shorter delay and a surrogate moving coordinate.
"""
from research.bobbin.lace_mark.bobbin_lace_mark import advance, command, load, verify
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import HEADER, age
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_dial.weft.queue_dial_weft import crossing, table
from research.queue_veto.uniform.queue_veto_uniform import backward


def template(n):
    return "1"+"0"*(20*n+8)+"0100001000010000100000"+"0"*(20*n)


def calendar(n):
    """Speed, width-only seal time, first positive report."""
    if n < 0:
        raise ValueError("negative width")
    length = len(HEADER)+143*(len(HEADER)+450*n+166+142)
    radius = (length+1)//2
    speed = 143 << (radius+radius.bit_length())
    delay = speed*age(1300*n+428, template(n))
    return speed, delay, delay+33*n+149+572*(4*n+1+delay)


def verify_dates(x, y):
    end = verify(x, y)
    speed, delay, due = calendar(len(x))
    j, tape = command(x, y)
    start = speed*age(j, tape)
    if end is None:
        if not start < delay:
            raise AssertionError("negative command too late")
        return None
    other = speed*age(j, "0"+tape[1:])
    next_at = speed*age(j+1, advance(j, tape, 1))
    unit = speed << j
    if tape != template(len(x)) or start != delay or other+2*unit != delay:
        raise AssertionError("wrong high or low reference")
    if not delay+33*len(x)+28+4*unit+144 < next_at < speed*age(end, "") < due-142:
        raise AssertionError("bad timing")
    return end


def pack(message):
    """At offset t expose a full raw header and tape for the t-th clock."""
    return "".join(backward(message, (0,)*t)+"0"*(2*t) for t in range(143))


def lane(address):
    return 118*(34-38-address) % 143


def replay(x, y, backend="auto"):
    n = len(x)
    message = HEADER+load(x, y)
    row, t, j, due = compile_row(x, y, pack(message), extra=n+2)
    slots = j+29*n+1+len(HEADER)
    windows = [(k, slots+k*len(message)+k*k, len(message)) for k in range(143)]
    mode, raw = sample(row, windows, backend)
    if raw != [message]*143:
        raise AssertionError("timed literal mismatch")
    gap = 1238*n+382
    address = j-19-gap-(t+28)
    phase = lane(address)
    edit = phase, address+phase
    when = t+28+crossing(gap, table())[0]
    later = when, address+when, 1
    values = sample(row, [(*edit, 1), later], backend)[1]
    if values != [bit(34), command(x, y)[1][0]]:
        raise AssertionError("bad launch or contact")
    if sample(row, [later], backend, flip=edit)[1] == values[1:]:
        raise AssertionError("contact did not reverse")
    events = tuple(first(row, "00", due+55, backend, site=2, vertical=True, flip=change)[1]
                   for change in (None, edit))
    if events != (due if x == y else None, None):
        raise AssertionError(("bad alarm", events))
    return mode, phase, when, events


if __name__ == "__main__":
    for a, b in (("", ""), ("0", "1"), ("1", "1"), ("01", "01"), ("01", "10")):
        print(repr(a), repr(b), verify_dates(a, b), *replay(a, b))
