"""Complete strobe arithmetic and a short ordinary Rule 30 receiver replay."""

from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.duplex.queue_dial_duplex import P, source
from research.queue_veto.fuse_track.queue_veto_fuse_track import gate
from research.track.signal.track_signal import body, encode, table, trace

PREMIUM = 4509105842814978
SPACING = 18027592649015298


def charge(k, tape):
    if k == 0:
        return 0
    return PREMIUM + (len(tape) >= 48) if tape.startswith("0") else 2*PREMIUM


def stamp(k, tape):
    return age(k, tape) + (charge(k, tape) << (k+2))


def calendar(w):
    """Select the trial without running the queue or comparing its inputs."""
    n = len(w)//17
    k = 40*len(w)+566
    scale = 18045254093506580+SPACING*(w[10*n] == "0")+SPACING*(w[14*n] == "0")
    return k, (scale << k)-age(0, encode(w))


def replay(m, a, b, pad="0", backend="auto"):
    w = source(m, a, b, pad)
    rules = table(P)
    j, trial = calendar(w)
    when = initial = age(0, encode(w))
    current = encode(w)
    pin = None
    for k, tape in trace(P, w, j+10):
        if tape != current or when != stamp(k, tape):
            raise AssertionError("clock or tape disagreement")
        if k == j:
            if when + (1 << j) != initial + trial:
                raise AssertionError("missed the scheduled command")
            pin = tape
        if not tape:
            break
        tail = tape[1:]
        emit = rules[k % 8] if tape[0] == "1" else ""
        current = tail+emit
        pop = (1 if tape[0] == "1" else 3) << k
        extra = 2*charge(k+1, current)-charge(k, tape)
        if extra < 0:
            raise AssertionError("negative correction")
        when += pop+(body(emit) << (k+2+len(tail)))+(extra << (k+2))
    if not pin or k != j+10 or (not tape) != (a != b):
        raise AssertionError("unexpected source result")
    mode, event, _ = gate(int(pin[0]), pin, backend=backend)
    _, other, _ = gate(int(pin[0]), pin, backend=backend, flip=True)
    if (event, other) != ((43, None) if a != b else (None, 43)):
        raise AssertionError("wrong stationary event")
    return mode, j, len(pin), body(pin), event, other


if __name__ == "__main__":
    for x in "01":
        for y in "01":
            print(x+y, *replay(0, x, y))
