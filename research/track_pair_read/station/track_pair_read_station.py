"""Two stationary Rule 30 columns and an external reference clock.

The clock runs the program header alone. It uses no actual samples, input
parameters or simulated queue state. This is a calibrated observer.
"""

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import panel


def age(program, a):
    return clock(program).period*(a+1)+1


def install(program, w, backend="auto"):
    x = encode(program, w, backend)
    return Row(x.data, x.start-age(program, body(w)))


def start(program, e):
    if e < 0:
        raise ValueError("negative epoch")
    return 2*clock(program).period << (6*e)


def epoch(program, t):
    if t < 0:
        raise ValueError("negative tick")
    return max(0, (t//start(program, 0)).bit_length()-1)//6


def choice(program, e):
    """Inverse proposal key, even for trials with no matching input."""
    if e < 0:
        raise ValueError("negative epoch")
    label = e+1
    size = label.bit_length()-1
    drop = ((label ^ e)+1).bit_length()-1
    n = max(0, size-drop)
    h = (label-(1 << size)) >> drop
    source, length, output = clock(program).packed(n, h)
    if length > n:
        return None
    d = source-(output << (3*(n-length)))
    return d if d >= 0 else None


def reference(program, e, backend="auto"):
    """Expected pair for every tick of a complete comparison window."""
    a = choice(program, e)
    s = start(program, e)
    if a is None:
        return [None]*(63*s)
    z = age(program, a)
    windows = ((t+z, 2*z, 2) for t in range(s, 64*s))
    return sample(Row(panel(program).header), windows, backend)[1]


def read(clean, actual, expected, restart, end):
    """One retained bit. A disabled trial supplies None."""
    clean = (clean or restart) and actual == expected
    return clean, clean and end


def replay(program, x, count, backend="auto"):
    """One continuous actual orbit from zero, plus independent calibration."""
    if count < 1:
        raise ValueError("need one or more epochs")
    finish = start(program, count)
    samples = sample(x, ((t, 0, 2) for t in range(finish)), backend)[1]
    clean = False
    reports = []
    # Prior to start(program, 0) clean is always false.
    for e in range(count):
        s = start(program, e)
        for t, pair in enumerate(reference(program, e, backend), s):
            clean, signal = read(clean, samples[t], pair, t == s, t+1 == 64*s)
            if signal:
                reports.append(t)
    return reports
