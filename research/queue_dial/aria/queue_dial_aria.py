"""Head-voltage calibration and short physical western-veto diagnostics."""
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_dial.weft.queue_dial_weft import crossing, table
from research.general.rule30.rule30 import binary
from research.track.signal.track_signal import trace


def voltage(j, tape, echo=0):
    """Read the parity of the number of full tap periods since calibration."""
    if min(j, echo) < 0:
        raise ValueError("negative rank or echo")
    n = age(j, binary(tape))+(1 << j)+(echo << (j+2))
    turns, rest = divmod(n, 2 << j)
    if rest:
        raise AssertionError("incorrect sample age")
    return str(turns % 2)


def verify(p, word, quota):
    result = []
    for j, tape in trace(p, word, quota):
        for k in (0, 1, 17):
            if voltage(j, tape, k) != (tape or "1")[0]:
                raise AssertionError("incorrect voltage")
        height = 5 << (quota+30)
        wait = height-(2054 << j)
        if wait < 0:
            raise AssertionError("negative phase offset")
        if wait+age(j, tape)+(1 << j) == height:
            result.append(j)
    return result


def replay(j, flag, backend="auto"):
    """Shortened stand-in for a passing pulse and two independent veto sites."""
    gap = 5*143*(j+1)+200
    row, start, pin, due = compile_row("0", "0" if flag else "1", extra=gap//286+1)
    address = pin-19-gap-start-28
    def point(phase):
        t = 143*j+(118*(phase-38-address)) % 143
        return t, address+t
    t, x = point(139)
    receipt = t+1, x-1
    direct = point(34)
    cross = start+28+crossing(gap, table())[0]
    contact = cross, address+cross, 1
    mode, data = sample(row, [(t, x-2, 6), (*receipt, 1), contact], backend)
    if data != ["001000", "1", str(int(flag))]:
        raise AssertionError(("bad contact", data))
    if sample(row, [(*receipt, 1)], backend, flip=(t, x))[1] != ["0"]:
        raise AssertionError("missing dependence on the source")
    windows = [(t+1+k, x+1+k, 32) for k in range(32)]+[contact]
    if sample(row, windows, backend)[1] != sample(row, windows, backend, flip=receipt)[1]:
        raise AssertionError("receipt edit leaked onto the head")
    if sample(row, [contact], backend, flip=direct)[1] == data[2:]:
        raise AssertionError("direct edit missed the head")
    events = tuple(first(row, "00", due+55, backend, site=2, vertical=True, flip=edit)[1]
                   for edit in (None, direct, receipt, (t, x)))
    if events[:3] != (due if flag else None, None, None):
        raise AssertionError(("bad stationary event", events))
    return mode, direct, (t, x), receipt, cross, events


if __name__ == "__main__":
    for w in "01":
        print(w, verify("0", w, 30), *replay(10, w == "0"))
