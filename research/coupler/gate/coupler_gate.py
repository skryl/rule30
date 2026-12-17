"""Finite memory after the moving observer supplies ordinary command heads.

The gate is clocked once per real cyclic tag command. Its only constants
are the initial phase and the scale of the chosen compiler.
"""

from collections import deque


class Gate:
    def __init__(self, scale):
        if not isinstance(scale, int) or scale <= 0:
            raise ValueError("positive alphabet scale required")
        self.delay = 32*scale+3
        self.phase = 0
        self.recent = deque(maxlen=12)
        self.pending = deque()

    def push(self, head):
        """Return true on an aligned marker followed by a low tap."""
        if head not in (0, 1):
            raise ValueError("binary command head required")
        self.recent.append(head)
        check = self.phase == 5
        self.phase = (self.phase+1) % 8
        if not check:
            return False
        due = len(self.pending) == self.delay and self.pending.popleft()
        x = self.recent
        self.pending.append(bool(len(x) == 12 and (x[0] or x[1]) and (x[10] or x[11])))
        return bool(due and not head)


def markers(heads):
    return [i+12 for i in range(0, len(heads)-13, 8)
            if (heads[i+2] or heads[i+3]) and (heads[i+12] or heads[i+13])]


def matches(scale, heads):
    offset = 256*scale+25
    return [j+offset for j in markers(heads) if j+offset < len(heads) and not heads[j+offset]]
