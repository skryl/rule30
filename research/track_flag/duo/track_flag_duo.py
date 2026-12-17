"""Two-cell, one-way universal Queue detector. Feed every ordinary tick.

The address and finite control are independent. The raw pair is an integer
in range(4), with the western bit at position zero. Thus 01 is encoded by 2.
"""

from dataclasses import dataclass

from research.track_flag.walk.track_flag_walk import clock, date, offer


def address(program, tick):
    """Fixed interpreter and time determine the absolute western site."""
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    e = max(0, ((tick//c.period).bit_length()-1)//16-1)
    request = offer(c, e)
    t = date(c, e, request)
    m = 4*(e+1)
    opening = request is not None and tick >= t-3
    lag = 2*m + min(8, opening+max(0, tick-t-m))
    return tick-2-lag


def stopped(old, now):
    """No eastern extension of old can produce now at unit speed."""
    same = (old ^ now) & 1 == 0
    return same if old & 2 else not same and not (now & 2)


@dataclass
class Reader:
    """One initial state, then a pair, three recent stop bits and a count."""
    old: int | None = None
    recent: int = 0
    count: int = 0

    def read(self, pair):
        if not 0 <= pair < 4:
            raise ValueError("expected two bits")
        if self.old is None:
            self.old = pair
            return False
        hit = self.count == 5 and self.old == 2 and pair == 3
        count = self.count if self.old == 0 else 0
        if pair == 0:
            count = min(5, count+1) if count else self.recent >> 2
        self.recent = (self.recent << 1 | stopped(self.old, pair)) & 7
        self.old = pair
        self.count = count
        return hit


@dataclass
class Small:
    """The same physical report times using the fourteen Duo.Small.pack codes."""
    state: int = 0

    def read(self, pair):
        if not 0 <= pair < 4:
            raise ValueError("expected two bits")
        old = self.state
        self.state = 1+pair
        if 1 <= old <= 4:
            if stopped(old-1, pair):
                self.state = 5
        elif 5 <= old <= 12:
            if old < 7 or pair == 0:
                self.state = min(12, old+1)
            elif old == 12 and pair == 2:
                self.state = 13
        return old == 13 and pair == 3
