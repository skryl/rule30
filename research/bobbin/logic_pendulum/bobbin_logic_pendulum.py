"""A one-bit phase signal and a five-way branch on one repeated source tape."""
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, send


ROW = (4, 4, 0, 2, 3)
TAG = ROW[1:]
UNIT = '0000100001100000010000010'
END = '00001000011010000010000'


def tape(n):
    """n+1 repetitions of ROW in the high FIFO, with write cursor 3."""
    if n < 0:
        raise ValueError("negative number of initial units")
    return UNIT*n+END


class Batch(NamedTuple):
    sweep: int
    level: int
    block: tuple[int, ...]

    @property
    def offset(self):
        return self.block.count(3) % 5

    @property
    def modulus(self):
        return 5**self.level

    def choice(self, n):
        """Which rule the first high at sweep self.sweep+2 will use."""
        if n < 0:
            raise ValueError("negative number of initial units")
        m, r = divmod(n+1, self.modulus)
        if r:
            raise ValueError("that input has already left the synchronized class")
        return (3+m*self.offset+self.sweep % 3) % 5

    def advance(self):
        split = bool(self.offset)
        cursor, child = send(3, self.block*(5 if split else 1))
        assert cursor == 3
        return Batch(self.sweep+1, self.level+split, child)


def batches(through):
    """One representative block per sweep. No input size is required."""
    if through < 0:
        raise ValueError("negative final sweep")
    x = Batch(0, 0, ROW)
    yield x
    for _ in range(through):
        x = x.advance()
        yield x


class Snapshot(NamedTuple):
    sweep: int
    commands: int
    bits: str

    @property
    def front(self):
        return self.bits[2] if len(self.bits) >= 3 else None

    @property
    def rear(self):
        return self.bits[-11] if len(self.bits) >= 11 else None

    @property
    def first_rule(self):
        i = self.bits.find('1')
        if i == -1:
            return None
        return (self.commands+i) % 5


def run(n, through):
    """Independent generation-by-generation replay of the literal binary source.

    One generation consumes the current binary queue and writes its
    children. This function does not use Batch, send or a supplied clock.
    """
    if through < 0:
        raise ValueError("negative final sweep")
    w = tape(n)
    t = 0
    yield Snapshot(0, t, w)
    for k in range(through):
        x = ''.join(SOURCE.rules[(t+i) % 5] for i, b in enumerate(w) if b == '1')
        t += len(w)
        w = x
        yield Snapshot(k+1, t, w)
