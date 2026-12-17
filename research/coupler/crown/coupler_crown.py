"""Check the five-record Bobbin comparison and the receiver timing.

The source and integer calculations are direct. The full physical
clock is too large for replay, so the raw comparison uses the short
terminal with the same five incoming sites.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.coupler.corridor_live.coupler_corridor_live import P
from research.coupler.corridor_terminal.coupler_corridor_terminal import replay
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import X, load, raw
from research.general.rule30.rule30 import binary


def depth(a, b, r):
    """Independent spacers in addition to the common delay."""
    base = (P*((2**71+47)*2**187-172851263031932406614325)-2)//33
    left = P*(33*2**187-3670128)//33
    right = P*(33*2**187-3940769933033472)//33
    return base+left*a+right*b+(r << 262)


@dataclass(frozen=True)
class Comparison:
    input_bits: str
    first_empty: int | None
    loop: tuple[int, int] | None
    head: int
    sample: int
    copies: int
    contact: int
    first_miss: int | None


def check(bits, r=0):
    bits = binary(bits)
    if len(bits) != 2 or r < 0:
        raise ValueError("two bits and a nonnegative delay required")
    a, b = map(int, bits)
    d = depth(a, b, r)
    w = load(bits[0]*2+bits[1]*2+"1")
    tape = raw(w, 264)
    seen = {}
    empty = loop = None
    for i, state in enumerate(tape):
        if not state:
            empty = i
            break
        key = (i % 5, state)
        if key in seen:
            loop = (seen[key], i-seen[key])
            break
        seen[key] = i
    if empty is loop is None:
        raise AssertionError("no cycle or exhaustion")
    h = int(tape[62][0])
    if (empty is None) != bool(h) or tape[63] != tape[62][1:]+X*h:
        raise AssertionError("command 62")
    sample = P*(launch(186, tape[62])-launch(0, w)+3*2**186)
    contact = 33*d+2
    copies, rem = divmod(contact-sample, P << 188)
    if rem or copies < 2**68:
        raise AssertionError("contact time")
    return Comparison(bits, empty, loop, h, sample, copies, contact,
                      605*d+171 if not h else None)


def short(result, backend="auto"):
    # One raw ray followed by zeros stays constant on that moving ray.
    # The caller checks the result of the actual terminal on this input.
    return tuple(replay(2, str(result.head), flip, backend) for flip in (False, True))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    report = check(args.bits, args.delay)
    print(report)
    for reading in short(report, args.backend):
        print(reading)
