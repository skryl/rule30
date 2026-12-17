"""A live bit gates the first of two arbitrary cyclic tag appendants."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.port.double_relay_port import PACKET, PERIOD, SETUP, Trace, observe
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import LABEL, install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import Program, binary
from research.two_feedback.five.two_feedback_five import PACKETS

CHOOSE = (0, 3, 2, 0, 0)
RESTART = (0, 0, 2, 0, 0)
HEAD = (None, "0", "1", "1", "0")


def _words(w, v):
    if not binary(w) or not binary(v).endswith("1"):
        raise ValueError("expected nonempty W and V ending in 1")


def source(w, v):
    """An ordinary cyclic tag program independent of the selector."""
    _words(w, v)
    return Program((w, v)+("",)*(len(w)+len(v)-1)+("11",))


def digit(long, bit):
    if bit is None:
        return 0
    return (2 if bit == "1" else 1) if long else (3 if bit == "1" else 4)


def send(a, b):
    x = digit(True, a)
    y = digit(False, b)
    return 0, x, x, y, y


def cycle(w, v):
    """Each send table reads one digit per appendant template."""
    _words(w, v)
    return (CHOOSE,)+tuple(send(a, v[i] if i < len(v) else None)
                           for i, a in enumerate(w+v))+(RESTART,)


def program(w, v, count):
    """The first pass writes the selected input pair."""
    _natural(count)
    turns = cycle(w, v)
    return tuple(table(SETUP if not i else turns[(i-1) % len(turns)]) for i in range(count))


@lru_cache(maxsize=4)
def _tape(w, v, count, backend):
    return tape(program(w, v, count+1), backend)


def install(w, v, count, bit=1, *, backend="auto"):
    _natural(count, bit)
    if bit > 1:
        raise ValueError("expected one bit")
    return Installation(pent_install(_tape(w, v, count, backend), 4*bit), 10, count)


def letters(trace: Trace):
    """The two head channels emit 0, 1, or None for the empty channel."""
    return tuple(HEAD[q] for _, q in trace.events)


def check(obs: Trace, p: Program, bit, edit):
    """Validate the measurements after they have been taken."""
    if obs.station[0] != 4*bit:
        raise AssertionError("wrong initial bit")
    if obs.events != tuple((PERIOD*i+1118, q) for i, q in enumerate(obs.station[1:])):
        raise AssertionError("unexpected stationary detector event")
    word = str(bit)+"1"
    for i, q in enumerate(obs.station[:-1]):
        if obs.entered[i] != PACKETS[LABEL[q]]:
            raise AssertionError("wrong entering packet")
        if i:
            _, word = list(p.states(word, 1, (i-1) % len(p.rules)))[-1]
        expected = word[:1] or None
        if HEAD[PACKET.index(obs.written[i])] != expected:
            raise AssertionError("wrong freshly written symbol")
        raw = obs.written[i]
        if i+1 == edit:
            raw ^= 128
            word = str(1-int(word[0]))+word[1:]
        if raw != PACKET[obs.station[i+1]] or HEAD[obs.station[i+1]] != (word[:1] or None):
            raise AssertionError("wrong returned symbol")
        if obs.station[i+1] in (1, 2) and obs.pin[i] != obs.station[i+1]-1:
            raise AssertionError("wrong selector on the return pin")
    return obs


def replay(w, v, count, bit=1, *, edit=None, backend="auto"):
    if edit is not None:
        _natural(edit)
        if (edit-1) % (len(w)+len(v)+2) == 1:
            raise ValueError("cannot edit the common second input symbol")
    part = install(w, v, count, bit, backend=backend)
    return check(observe(part, edit, backend=backend), source(w, v), bit, edit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("v")
    parser.add_argument("--count", type=int, default=11)
    parser.add_argument("--bit", type=int, choices=range(2), default=1)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    trace = replay(args.w, args.v, args.count, args.bit, edit=args.edit)
    print("Packets before any edit", trace.written)
    print("Station labels", trace.station)
    print("Fixed detectors", tuple((t, HEAD[q] or "ε") for t, q in trace.events))
