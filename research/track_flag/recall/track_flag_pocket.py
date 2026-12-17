"""Single-register implementation of the one-cell Solo receiver.

The immutable program fixes the transition map. All mutable state is a
nonnegative integer below count, initially 1. Use track_flag_slate.address
for the observation path. The transition itself has no clock input.
"""

from bisect import bisect_right
from itertools import accumulate

from research.track_pair_read.single.track_pair_read_single import Reader as Marker


def trigger(state, bit):
    """Advance the 46-state marker with its built-in three-tick delay."""
    if state < 39:
        marker = Marker(state)
        return (39 if marker.read(bit) else marker.state), False
    if state == 39:
        return 40+bit, False
    if state < 42:
        return 42+2*(state-40)+bit, False
    marker = Marker(5)
    marker.read((state-42) >> 1)
    marker.read((state-42) & 1)
    marker.read(bit)
    return marker.state, True


TRIGGERS = tuple(tuple(trigger(s, b) for b in (0, 1)) for s in range(46))


class Pocket:
    """Fixed transition map. Pointer 0 is failure and 1..size are idle."""

    initial = 1

    def __init__(self, program):
        self.rules = program.rules
        self.size = len(self.rules)
        self.starts = tuple(accumulate(map(len, self.rules), initial=self.size+1))
        self.pointers = self.starts[-1]
        self.count = 46*4099*self.pointers

    def packet(self, pointer, bits):
        """Act on one 12-bit packet with its four leading zeros removed."""
        if bits & 1024:
            pointer = 1
        if not pointer:
            return 0, False
        if bits & 512:
            if pointer > self.size:
                return 0, False
            phase = pointer-1
            if bits & 7:
                pointer = 1+(phase+1) % self.size
            if bits & 7 == 6 and self.rules[phase]:
                pointer = self.starts[phase]
        expected = bits >> 3 & 7
        if not expected and pointer > self.size:
            j = bisect_right(self.starts, pointer)-1
            expected = 4+2*int(self.rules[j][pointer-self.starts[j]])
            pointer += 1
            if pointer == self.starts[j+1]:
                pointer = 1+(j+1) % self.size
        if expected != bits >> 6 & 7:
            return 0, False
        return pointer, bool(bits & 2048) and pointer <= self.size

    def receive(self, value, bit):
        """Consume a single payload bit and return the packet register."""
        piece, pointer = divmod(value, self.pointers)
        report = False
        if piece < 4:
            piece += 1
        else:
            v = 2*(piece-3)+bit
            if v < 4096:
                piece = v+3
            else:
                pointer, report = self.packet(pointer, v-4096)
                piece = 0
        return piece*self.pointers+pointer, report

    def step(self, state, bit):
        """Return the new integer state and the report on this tick."""
        if not 0 <= state < self.count or bit not in (0, 1):
            raise ValueError("invalid state or sample")
        width = 4099*self.pointers
        marker, value = divmod(state, width)
        marker, consume = TRIGGERS[marker][bit]
        report = False
        if consume:
            value, report = self.receive(value, bit)
        return marker*width+value, report
