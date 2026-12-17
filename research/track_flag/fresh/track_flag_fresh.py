"""Start on any ordinary tick of the Solo path without the earlier trace.

The sender and the unedited Rule 30 orbit are unchanged. A waiting
receiver counts consecutive delivered ones. The tenth one marks a
packet boundary. It then requires a first-packet flag before accepting.
"""

from research.track_flag.recall.track_flag_pocket import Pocket, TRIGGERS
from research.track_flag.slate.track_flag_slate import Buffer


class FreshPocket(Pocket):
    """A single integer register, initially zero at any starting tick."""

    initial = 0

    def __init__(self, program):
        super().__init__(program)
        self.width = 10+4099*self.pointers
        self.count = 46*self.width

    def step(self, state, bit):
        if not 0 <= state < self.count or bit not in (0, 1):
            raise ValueError("invalid state or sample")
        marker, value = divmod(state, self.width)
        marker, consume = TRIGGERS[marker][bit]
        report = False
        if consume:
            if value < 10:
                # Entering value 10 selects empty prefix and failed pointer 0.
                value = value+1 if bit else 0
            else:
                value, report = self.receive(value-10, bit)
                value += 10
        return marker*self.width+value, report


class FreshSolo:
    """The same startup gate driving the original uncompressed verifier."""

    def __init__(self, program):
        self.marker = 0
        self.streak = 0
        self.buffer = Buffer(program)
        self.buffer.ok = False

    def read(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected a bit")
        self.marker, consume = TRIGGERS[self.marker][bit]
        if not consume:
            return False
        if self.streak < 10:
            self.streak = self.streak+1 if bit else 0
            return False
        return self.buffer.push(bit)
