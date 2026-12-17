"""Repeated-block arithmetic in the autonomous five-rule source."""
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, send


BASES = tuple(tuple(map(int, s)) for s in ('112243', '004341', '143442'))


def rank(sweeps):
    """Maximum number of low base-five digits read by this sweep."""
    if sweeps < 0:
        raise ValueError("expected a nonnegative number of sweeps")
    return sweeps - sweeps//3


class Register(NamedTuple):
    write: int
    left: tuple[int, ...]
    block: tuple[int, ...]
    right: tuple[int, ...]

    def input(self, n):
        if n < 0:
            raise ValueError("expected a nonnegative repetition count")
        return State(self.write, self.left+self.block*n+self.right)

    @property
    def active(self):
        return self.block.count(3) % 5 != 0

    def step(self, n):
        """Advance one whole sweep without expanding the n copies."""
        if n < 0:
            raise ValueError("expected a nonnegative repetition count")
        width = 5 if self.active else 1
        q, d = divmod(n, width)
        entry, left = send(self.write, self.left)
        exit_phase, block = send(entry, self.block*width)
        assert exit_phase == entry
        write, right = send(entry, self.block*d+self.right)
        return Register(write, left, block, right), q

    def history(self, n, sweeps):
        """Actual write residues from initial installation through sweeps."""
        if sweeps < 0 or n < 0:
            raise ValueError("expected nonnegative counts")
        x = self
        result = [x.write]
        for _ in range(sweeps-1):
            x, n = x.step(n)
            result.append(x.write)
        if sweeps:
            # Only the last write cursor is needed, so omit its child word.
            jump = x.left.count(3)+n*x.block.count(3)+x.right.count(3)
            result.append((x.write+jump) % 5)
        return tuple(result)

    def affine(self, d, sweeps):
        """One output register valid for every count d+5**rank(sweeps)*n."""
        if d < 0:
            raise ValueError("expected a nonnegative offset")
        extra = rank(sweeps)
        x = self
        for _ in range(sweeps):
            extra -= x.active
            x, d = x.step(d)
        assert extra >= 0
        return Register(x.write, x.left, x.block * 5**extra, x.block*d+x.right)
