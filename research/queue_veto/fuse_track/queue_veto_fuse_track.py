"""Track command ten and its one-cell receiver, checked separately."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuseline.queue_veto_fuseline import first010
from research.general.rule30.rule30 import Row, binary
from research.track.signal.track_signal import trace, encode
from research.track.span.track_span import age


def launch(p, b):
    """Command count, current tape, elapsed strobes, voltage strobe."""
    j, tape = list(trace(p, str(int(b)), 10))[-1]
    initial = age(0, encode(str(int(b))))
    return j, tape, age(j, tape)-initial, age(j, tape)+(1 << j)


def gate(b, tail="", horizon=320, backend="auto", *, flip=False):
    """Start at a received voltage. This is not a full Track replay."""
    left = "".join(bit(123-i) for i in range(143))
    x = Row(str(int(b))+"0"*11+binary(tail), 19, left)
    windows = [(t, j, 1) for t in range(horizon+1) for j in (0, -13)]
    runner, values = sample(x, windows, backend, flip=(0, 19) if flip else None)
    trace0 = "".join(values[::2])
    trace1 = "".join(values[1::2])
    return runner, first010(trace0), first010(trace1)
