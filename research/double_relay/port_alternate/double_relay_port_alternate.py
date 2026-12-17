"""Two nonempty serial payloads alternate at a stationary Rule 30 port."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay.port.double_relay_port import SETUP, observe
from research.double_relay.port_serial.double_relay_port_serial import CHOOSE, HEAD, check, send
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import install as pent_install, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import Program, binary

RESTART = (0, 0, 1, 0, 2)


def _validate(w, v):
    if not binary(w) or not binary(v).endswith("1") or (w+v)[len(v)-1] != "0":
        raise ValueError("need nonempty W, a final 1 in V, and a 0 in WV at position len(V)-1")


def source(w, v):
    """Only one branch writes the padding and only the other writes 01."""
    _validate(w, v)
    return Program((w, v)+("",)*(len(v)-1)+("0"*len(w)+"11",)+("",)*(len(w)-1)+("01",))


def cycle(w, v):
    """A single fixed cycle. No initial bit or round index is used."""
    _validate(w, v)
    pairs = zip(w+v, v+"0"*len(w), strict=True)
    return (CHOOSE,)+tuple(send(a, b) for a, b in pairs)+(RESTART,)


def program(w, v, count):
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


def replay(w, v, count, bit=1, *, edit=None, backend="auto"):
    """Reverse a fresh selector or the last 1 of a long round."""
    if edit is not None:
        _natural(edit)
        if edit % (len(w)+len(v)+2) not in (0, 1):
            raise ValueError("edit must enter a new round or finish a long one")
    part = install(w, v, count, bit, backend=backend)
    return check(observe(part, edit, backend=backend), source(w, v), int(bit), edit)


def highs(trace):
    return tuple(t for t, q in trace.events if HEAD[q] == "1")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("v")
    parser.add_argument("--count", type=int, default=12)
    parser.add_argument("--bit", type=int, choices=range(2), default=1)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    trace = replay(args.w, args.v, args.count, args.bit, edit=args.edit)
    print("Cyclic appendants", source(args.w, args.v).rules)
    print("Station labels", trace.station)
    print("Packets before any edit", trace.written)
    print("Fixed detectors", tuple((t, HEAD[q] or "ε") for t, q in trace.events))
    print("High events", highs(trace))
