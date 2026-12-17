"""A fixed two-tick observer, two moving input bits and no launch clock."""
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def pair(u, v, suffix="", tail="0"):
    if min(u, v) < 0:
        raise ValueError("negative operand")
    a, b = 4*u+4, 4*v+4
    return Row("1"+"0"*(a+b-1)+"1"+binary(suffix), -a, "01", tail)


def arm(m, left, right, suffix="", tail="0"):
    if m < 1 or left not in (0, 1) or right not in (0, 1):
        raise ValueError("positive half-distance and two bits required")
    return Row(str(int(left))+"0"*(4*m-1)+str(int(right))+"00"+binary(suffix),
               -2*m, "01", tail)


def detect(trace):
    """Return the completion tick of the first falling edge."""
    i = trace.find("10")
    return None if i < 0 else i+1


def compare(u, v, suffix="", tail="0", *, backend="python"):
    x = pair(u, v, suffix, tail)
    duration = 4*max(u, v)+30
    _, bits = sample(x, [(s, 0, 1) for s in range(duration)], backend)
    trace = "".join(bits)
    t = detect(trace)
    if t != (4*v+6 if v <= u else None):
        raise AssertionError(("wrong comparison", u, v, t))
    if t is not None and int(trace[t-2]) != int(v < u):
        raise AssertionError("incorrect equality bit")
    return t, None if t is None else int(trace[t-2])


@dataclass(frozen=True)
class Report:
    first: int | None
    trace: str
    rails: tuple


def replay(m, left, right, suffix="", tail="0", *, edits=(), backend="python"):
    """Follow both rails at each even tick. Diagnostic flips come after reads."""
    x = arm(m, left, right, suffix, tail)
    changes = []
    for i, east in edits:
        if not 0 <= i < m or east not in (0, 1):
            raise ValueError("edit outside the flight")
        changes.append((2*i, (1 if east else -1)*2*(m-i)))
    stop = 2*m+26
    windows = [(t, 0, 1) for t in range(stop)]
    rails = [(2*i, 2*(m-i)) for i in range(m)]
    windows += [(t, d, 1) for t, h in rails for d in (-h, h)]
    windows.sort()
    _, raw = sample(x, windows, backend, flips=changes)
    data = dict(zip(windows, raw))
    trace = "".join(data[t, 0, 1] for t in range(stop))
    pairs = tuple(data[t, -h, 1]+data[t, h, 1] for t, h in rails)
    if not edits:
        expected = str(int(left))+str(int(right))
        if any(a != expected for a in pairs):
            raise AssertionError("missing or displaced input")
        if detect(trace) != (2*m+2 if left and right else None):
            raise AssertionError("wrong gate output")
        if not (left and right):
            delay = 2*m if left or right else 2*m+2
            if trace != "0"*delay+"1"*(stop-delay):
                raise AssertionError("false output in a quiet control")
    return Report(detect(trace), trace, pairs)


def main():
    for u, v in [(9, 10), (10, 10), (11, 10)]:
        print(u, v, compare(u, v))
    for left in (0, 1):
        for right in (0, 1):
            r = replay(20, left, right)
            print((left, right), r.first, r.trace[38:48])
    for changes in [(), ((4, 0),), ((17, 1),), ((4, 0), (17, 1))]:
        print("dormant, changes", changes, replay(20, 0, 0, edits=changes).first)


if __name__ == "__main__":
    main()
