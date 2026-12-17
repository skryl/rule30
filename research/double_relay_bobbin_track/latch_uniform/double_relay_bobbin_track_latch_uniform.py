"""Same modular launch dates under a fixed decimation, starting at pulse zero.

The witness uses binary payload 010 on both sides. Input padding survives
only through ignored halving positions. All retained dates come from
individual cyclic-tag commands and the Queue launch-rank identity.
"""
from collections import deque
from dataclasses import dataclass
from math import lcm

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import reports
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


CORRECTION = 789502740778010491748937
PAYLOAD = "010"


@dataclass(frozen=True)
class Witness:
    modulus: int
    block: int
    copies: int
    width: int
    stride: int

    def word(self, live):
        """Five equal blocks with selected middle bit live."""
        bits = ["0"]*(5*self.width)
        for i in range(1, self.copies+1):
            if live:
                bits[i*self.block] = "1"
        bits[2*self.width+(0 if live else self.block)] = "1"
        return "".join(bits)


def witness(modulus, minimum=0):
    """Construct a common decimation indistinguishable modulo modulus."""
    if modulus <= 0 or minimum < 0:
        raise ValueError("expected a positive modulus and a nonnegative bound")
    # If 2^(24d) is idempotent modulo p then all positive multiples
    # of d have the same power, as do n and n+d for every n >= d.
    step = pow(2, 24, modulus)
    power, d = step, 1
    while power*power % modulus != power:
        power = (power*step) % modulus
        d += 1
    copies = CORRECTION % modulus
    width = 1 << 6
    while width <= d*(copies+1):
        width <<= 11
    unit = lcm(920, 8*d)
    bound = max(minimum, 200*(width-1)+280)
    return Witness(modulus, d, copies, width, (bound//unit+1)*unit)


def retained(word, stride, count):
    """Launch zero and count positive launches. No date rounding."""
    if not word or stride <= 0 or count < 0:
        raise ValueError("need a word, a positive stride and a nonnegative count")
    p = latch(PAYLOAD).program
    period = Board(0, header(p)).P
    start = encode(word)
    initial = body(start)+1
    queue = deque(start)
    for j in range(stride*count+1):
        if j % stride == 0:
            tape = "".join(queue)
            elapsed = ((body(tape)+1) << (3*j))-initial
            yield period*elapsed, tape
        if j < stride*count and queue.popleft() == "1":
            queue.extend(p.rules[j % 8])


if __name__ == "__main__":
    case = witness(47)
    print(case)
    for live in (False, True):
        word = case.word(live)
        dates, tapes = zip(*retained(word, case.stride, 3))
        print("ones", [i for i, b in enumerate(word) if b == "1"])
        print("residues", [t % case.modulus for t in dates])
        print("first retained return", tapes[1])
        print("timestamp cache", list(reports(dates)))
