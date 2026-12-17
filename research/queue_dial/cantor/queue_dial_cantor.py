"""Compiled Track calendar in factored units plus two short physical replays."""
from research.general.orbits.orbits import first, sample
from research.queue_dial.choir.queue_dial_choir import lane
from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_dial.quota.queue_dial_quota import TEN, scan, targets
from research.queue_dial.weft.queue_dial_weft import crossing, table as visits
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Row
from research.track.signal.track_signal import encode, table, trace


def schedule(p, word, h):
    """Measure long intervals in units of 143 times a known power of two."""
    tape = encode(word)
    flag, m = scan(tape, targets(p, h))
    count = 143*(h+1)
    header = sum(map(len, table(p)))
    width = header+count*(header+len(tape)+count-1)
    radius = (width+1)//2
    duration = 155+3040*m
    shift = radius+radius.bit_length()+40*duration+1000*(h+1)
    height = 5 << (h+30)
    states = dict(trace(p, word, h+30))
    ten, warnings = [], []
    for j in range(h+1):
        wait = height-(2053 << j)
        if wait < 0:
            raise AssertionError("negative preload")
        if j not in states:
            break
        instant = wait+age(j, states[j])
        if (instant == height) != (states[j] == TEN):
            raise AssertionError("spurious appointment")
        if instant == height:
            ten.append(j)
        if instant == height and j % 8 == 2:
            warnings.append(j)
            twin = wait+age(j, "0"*10)
            written = wait+age(j+1, states[j+1])
            end = wait+age(j+30, states[j+30])
            if not (len(tape) <= j and twin+(2 << j) == height and
                    written == height+(524289 << j) and
                    states[j+1] == "0"*9+encode("0") and states[j+30] == "" and
                    written < end <= 2*height):
                raise AssertionError("bad write, reference or endpoint")
    if (flag == 2) != bool(ten) or len(warnings) > 1:
        raise AssertionError("incorrect acceptance")
    return shift, duration, ten, warnings


def headers(p, word, offsets, backend="auto"):
    """Expose exactly the timed messages in a short contiguous sub-bank."""
    msg = "".join(table(p))+encode(word)
    data, windows, start = [], [], 0
    for t in offsets:
        windows.append((t, start+t, len(msg)))
        data.append(backward(msg, (0,)*t)+"0"*(2*t))
        start += len(msg)+2*t
    mode, observed = sample(Row("".join(data)), windows, backend)
    if observed != [msg]*len(windows):
        raise AssertionError("timed header")
    return mode, len(observed)


def replay(j, flag, backend="auto"):
    """Shorten the receiver and substitute a known gap on its bare flank."""
    gap = 5*143*(j+1)+200
    row, start, pin, due = compile_row("0", "0" if flag else "1", extra=gap//286+1)
    address = pin-19-gap-start-28
    t = 143*j+lane(address)
    edit = (t, address+t)
    cross = start+28+crossing(gap, visits())[0]
    contact = (cross, address+cross, 1)
    mode, values = sample(row, [(*edit, 1), contact], backend)
    if values != ["1", str(int(flag))]:
        raise AssertionError("bad head or contact bit")
    if sample(row, [contact], backend, flip=edit)[1][0] == values[1]:
        raise AssertionError("contact unchanged")
    events = tuple(first(row, "00", due+55, backend, site=2, vertical=True, flip=flip)[1]
                   for flip in (None, edit))
    if events != (due if flag else None, None):
        raise AssertionError(("bad alarm", events))
    return mode, t, cross, events


if __name__ == "__main__":
    for word in "01":
        shift, duration, ranks, warnings = schedule("0", word, 10)
        print(word, shift, duration, ranks, warnings, *headers("0", word, range(1430, 1573)))
        print(*replay(10, bool(ranks)))
