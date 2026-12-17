"""Arithmetic version of the serial address calculation.

The loop bound is the size of the fixed rule table. All multiplications,
integer quotients, bit lengths and shifts cost one operation in the stated
wide-word model. Python's actual bit complexity grows with the timestamp.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body
from research.track_pair_read.overview.track_pair_read_serial import appointment, panel


def repeat(count, pitch):
    """A geometric sum with one bit at each lane's low end."""
    return ((1 << (count*pitch))-1)//((1 << pitch)-1)


@dataclass(frozen=True)
class Clock:
    period: int
    blank: int
    rules: tuple[tuple[int, int], ...]
    longest: int

    def packed(self, n, h):
        """Return B(h), length of output and B(output) if length fits.

        h is the low-end-first integer with exactly n significant slots,
        including trailing zero symbols. An output longer than n cannot
        fit a trial, so its payload is omitted.
        """
        if n == 0:
            return 0, 0, 0
        s = 4*(n+1)*(self.longest+1)+4
        row = s*n
        scale = 1 << s
        radix = 1 << row
        ones = repeat(n, row)
        bits = h*repeat(n, row-1) & ones
        source = (4*ones+2*bits) % (radix-8)
        sizes = chunks = 0
        phases = repeat(n, len(self.rules)*row)
        for phase, (length, payload) in enumerate(self.rules):
            chosen = bits & (phases << (row*phase))
            sizes += chosen*length
            chunks += chosen*payload
        inclusive = sizes*ones % (1 << (row*n))
        total = inclusive >> (row*(n-1))
        if total > n:
            return source, total, None
        exclusive = inclusive << row & ((1 << (row*n))-1)

        # Row i corresponds to a deletion. Column k is an output offset.
        # Compare the pre-deletion output length in each row with every k.
        columns = repeat(n, s)
        numbers = (columns*columns << s) % radix
        diff = (exclusive*columns) ^ (numbers*ones)
        high = (columns*ones) << (s-1)
        hits = ((high-diff) & high) >> (s-1)
        selected = chunks*columns & (hits*(scale-1))
        # First collapse the row labels by setting radix = 1, then
        # substitute 8 for the column radix to concatenate the chunks.
        return source, total, (selected % (radix-1)) % (scale-8)

    def ray(self, strobe):
        """Moving-frame offset at ordinary tick period*strobe."""
        if strobe < 0:
            raise ValueError("negative strobe")
        e = max(0, (strobe//3).bit_length()-1)//2
        scale = 16*(self.period+1)
        width = max(0, (e//scale).bit_length()-1)//4
        block = scale << (3*width)
        bits = e//block & ((1 << width)-1)
        start = block*((1 << width)+bits)
        if e == start and strobe == 3 << (2*e):
            return -2
        mark = (1 << width)+bits
        drop = ((mark-1 ^ mark)+1).bit_length()-1
        n, h = max(0, width-drop), bits >> drop
        height = 1 << (3*n)
        i = e-start
        if i < 0 or i >= 8*self.period*height:
            return self.blank
        source, length, output = self.packed(n, h)
        if length > n:
            return self.blank
        wait = height-source-1+(output << (3*(n-length)))
        if (strobe == appointment(e, wait+7*height, False)
                or strobe == appointment(e, wait+3*height, True)):
            return -3-i
        return self.blank


@lru_cache(maxsize=32)
def clock(program):
    """One-time compilation, depending only on the fixed table."""
    q = panel(program)
    return Clock(q.P, len(q.data)+2,
                 tuple((len(r), body(r)) for r in program.rules),
                 max(map(len, program.rules)))
