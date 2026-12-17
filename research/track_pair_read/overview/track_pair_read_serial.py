"""One cell at each P-tick strobe, sampled on a predetermined path.

Reference implementation of TrackPairReadSerial. No trial knows the
input or the result of any preceding sample. Full timestamps can be far
too large to materialize. Use the reduced photographs for raw replays.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import Board, body, header
from research.general.rule30.rule30 import binary
from research.track_pair_read.overview.track_pair_read import written


def mark(z):
    return int("1" + binary(z)[::-1], 2)


def label(period, epoch):
    scale = 16*(period+1)
    n = max(0, (epoch//scale).bit_length()-1)//4
    payload = epoch//(scale << (3*n))
    return "".join(str(payload >> i & 1) for i in range(n))


def base(period, z):
    return 16*(period+1)*mark(z) << (3*len(z))


def proposal(z):
    return binary(z).lstrip("0")[1:]


def appointment(epoch, date, first):
    return date + ((11 if first else 7) - date % 3 << (2*epoch))


@lru_cache(maxsize=32)
def panel(program):
    return Board(0, header(program))


def ray(program, strobe):
    """Offset relative to t, at absolute ordinary tick t = P*strobe."""
    if strobe < 0:
        raise ValueError("negative strobe")
    board = panel(program)
    epoch = max(0, (strobe//3).bit_length()-1)//2
    z = label(board.P, epoch)
    start = base(board.P, z)
    if epoch == start and strobe == 3 << (2*epoch):
        return -2
    blank = len(board.data)+2
    h = proposal(z)
    height = 1 << (3*len(h))
    i = epoch-start
    if i < 0 or i >= 8*board.P*height:
        return blank
    v = written(program, h)
    m = len(h)-len(v)
    if m < 0:
        return blank
    wait = height-body(h)-1+(body(v) << (3*m))
    if (strobe == appointment(epoch, wait+7*height, False)
            or strobe == appointment(epoch, wait+3*height, True)):
        return -3-i
    return blank


@dataclass
class Monitor:
    armed: bool = False

    def read(self, strobe, high):
        """Feed every strobe in order. Omitting zeros preserves all replies."""
        if not high:
            return False
        fire = self.armed and strobe % 3 == 2
        self.armed = strobe % 3 == 0
        return fire
