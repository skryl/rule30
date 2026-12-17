"""Compile a record-colour receiver to an ordinary left-to-right tape scan."""

from dataclasses import dataclass

from research.general.rule30.rule30 import binary


def block(slot, bit, following):
    """Complete colour block before the next suffix record."""
    d = (1, 3, 9)[slot]
    if bit == "0":
        a = (8, 9)
    elif following is None:
        a = (10, 11)
    elif following == "0":
        a = (10,)
    else:
        a = (10, 11, 0)
    return tuple((i*d) % 13 for i in a)


def tail(slot):
    """Two terminal colours followed by doubling along the powers of two."""
    yield 0
    yield (1, 3, 9)[slot]
    x = (3, 9, 1)[slot]
    while True:
        yield x
        x = 2*x % 13


@dataclass(frozen=True)
class Scan:
    """Rows are indexed by state, columns by colour. None means alarm."""
    table: tuple
    start: int = 0

    def __post_init__(self):
        if self.start not in range(len(self.table)):
            raise ValueError("no initial state")
        for row in self.table:
            if len(row) != 13 or any(q is not None and q not in range(len(self.table))
                                     for q in row):
                raise ValueError("expected thirteen valid transitions")

    def send(self, state, bit):
        live, slot, last = state
        if last is not None:
            for c in block(slot, last, bit):
                if live is not None:
                    live = self.table[live][c]
            slot = (slot+1) % 3
        return live, slot, bit

    def accepting(self, state):
        live, slot, _ = self.send(state, None)
        for n, c in enumerate(tail(slot)):
            if live is None:
                return True
            if n == 2 + 13*(len(self.table)+1):
                return False
            live = self.table[live][c]

    def check(self, word):
        state = (self.start, 0, None)
        for bit in binary(word):
            state = self.send(state, bit)
        return self.accepting(state)
