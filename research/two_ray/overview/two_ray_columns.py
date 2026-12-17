"""Bit-parallel replay of a moving Rule 30 prefix.

A column records a cell's ENTIRE time series over one period of the
prefix through it. This costs exponential space in the number of rays,
but supports fast random access and finds rays in order without a table.
"""


def extend(first, second, initial):
    """One new column of initial value 0 or 1 driven by two earlier ones."""
    n, a = first
    m, b = second
    if m < n:
        b |= b << m
    # b_d(t+1) = b_d(t) XOR (b_{d-1}(t) OR b_{d-2}(t)).
    # Parallel prefix XOR of the driving bits.
    v, stride = a | b, 1
    while stride < n:
        v ^= v << stride
        stride *= 2
    mask = (1 << n)-1
    out = (v << 1) & mask
    if initial:
        out ^= mask
    # Odd parity means the next block starts with the opposite value.
    # The entire first block is then complemented and the period doubles.
    if (v >> (n-1)) & 1:
        return n*2, out | ((mask ^ out) << n)
    return n, out


class Orbit:
    """Finite row with a rightmost 1 at the origin of the moving frame."""
    def __init__(self, seed=1):
        if seed <= 0 or not seed & 1:
            raise ValueError("expected a positive odd packed row")
        self.seed = seed
        self.width = seed.bit_length()-1
        self.source = lambda d: (seed >> d) & 1
        self.columns = [(1, 1)]
        self.rays = []

    @classmethod
    def projected(cls, width, source):
        """Supply a finite row one bit at a time, from its rightmost 1."""
        if width < 0 or source(0) != 1:
            raise ValueError("invalid projected row")
        orbit = cls()
        orbit.seed = None
        orbit.width = width
        orbit.source = lambda d: source(d) if d <= width else 0
        return orbit

    def column(self, d):
        """Period of sites 0..d and packed values of site d at times 0..P-1."""
        if d < 0:
            return 1, 0
        while d >= len(self.columns):
            k = len(self.columns)
            pair = self.columns[-2] if k > 1 else (1, 0)
            col = extend(self.columns[-1], pair, self.source(k))
            if col[0] > self.columns[-1][0]:
                self.rays.append(k)
            self.columns.append(col)
        return self.columns[d]

    def distance(self, i):
        """First site whose addition doubles the prefix period to 2^(i+1)."""
        if i < 0:
            raise ValueError("negative index")
        while i >= len(self.rays):
            self.column(len(self.columns))
        return self.rays[i]

    def bit(self, t, d):
        period, history = self.column(d)
        return (history >> (t % period)) & 1

    def digit(self, t, i):
        return self.bit(t, self.distance(i))

    def word(self, t, n):
        return tuple(self.digit(t, i) for i in range(n))

    def phase(self, record, t=0):
        """Earliest phase at least t matching this prefix."""
        for i, expected in enumerate(record):
            if self.digit(t, i) != expected:
                t += 1 << i
        return t


marker = Orbit()
column, distance = marker.column, marker.distance
bit, word, phase = marker.bit, marker.word, marker.phase


class Reader:
    """Reject backward measurements while fast-forwarding the actual orbit."""
    def __init__(self, orbit=marker):
        self.last = self.reads = 0
        self.orbit = orbit

    def __call__(self, t, d):
        if t < self.last or d < 0:
            raise ValueError("out-of-order or invalid measurement")
        self.last = t
        self.reads += 1
        return self.orbit.bit(t, d)
