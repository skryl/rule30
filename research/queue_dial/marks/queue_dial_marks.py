"""An external two-counter interpreter using only copies and comparisons
of spacings between the two rightmost high cells of a live Rule 30 row.
"""
from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, distances, validate


TRANSFER = (("decX", 1, 2), ("incY", 0), ("decY", 3, 4), ("incX", 2), ("halt",))
EXAMPLE3 = (("decX", 3, 1), ("incX", 2), ("decX", 0, 3), ("halt",))


def step(bits):
    return bits ^ ((bits << 1) | (bits << 2))


def seed(n, offset=0):
    if n < 0:
        raise ValueError("negative input")
    bits = 1
    for _ in range(1 << n):
        bits = step(bits)
    return Row(bin(bits)[2:], offset-2*(1 << n))


def gap(bits):
    """The rightmost high is bit zero in the moving frame."""
    if not bits & 1 or bits == 1:
        raise ValueError("expected two high cells behind the edge")
    west = bits ^ 1
    return (west & -west).bit_length()-1


class Reader:
    """Two saved locations, one disposable location, finite control."""

    def __init__(self, table, pc):
        self.table = table
        self.pc = pc
        self.registers = None
        self.temp = None
        self.mode = "new"

    def open(self, z):
        self.temp = None
        self.mode = "first"
        if self.table[self.pc][0] == "halt":
            self.mode = "halted" if z == 1 else "armed"
        return State(self.pc, *self.registers)

    def advance(self, z):
        if self.mode == "new":
            self.registers = [z, 1]
            return self.open(z)
        if self.mode == "armed":
            if z == 1:
                self.mode = "halted"
            return
        if self.mode == "halted":
            return

        op, *targets = self.table[self.pc]
        index = 0 if op[-1] == "X" else 1
        mark = self.registers[index]
        if op.startswith("inc"):
            if z <= mark:
                return
            if self.mode == "first":
                self.mode, self.temp = "second", z
                return
            self.registers[index] = min(self.temp, z)
        elif mark == 1:
            self.pc = targets[1]
            return self.open(z)
        elif self.mode == "first":
            if z >= mark:
                self.mode = "second"
            return
        elif z < mark:
            if self.temp is None or self.temp < z:
                self.temp = z
            return
        else:
            if self.temp is None:
                raise AssertionError("a positive decrement needs an intervening gap")
            self.registers[index] = self.temp
        self.pc = targets[0]
        return self.open(z)


def observe(table, pc, row, horizon, stride=1):
    if horizon < 0 or stride < 1:
        raise ValueError("expected nonnegative horizon and positive stride")
    reader = Reader(table, pc)
    bits = int(row.data, 2)
    visits, rows, alarm = [], {}, None
    for t in range(horizon+1):
        if t:
            bits = step(bits)
        active = reader.advance(gap(bits))
        if active is not None:
            visits.append((t, active))
        if t % stride == 0 or active is not None or t == horizon:
            rows[t] = bits
        if reader.mode == "halted":
            alarm, rows[t] = t, bits
            break
    return visits, alarm, rows


def expected(table, pc, n, horizon):
    """Independent instruction interpreter and modular dates for checking."""
    state = State(pc, n, 0)
    origin, t = 1 << n, 0
    trail = []
    while t <= horizon:
        trail.append((t, state))
        op = table[state.pc][0]
        if op == "halt":
            t += (origin+t+1) % 2
            return trail, t if t <= horizon else None
        r = state.x if op[-1] == "X" else state.y
        if op.startswith("dec") and r == 0:
            t += 1
        else:
            period = 1 << (r+int(op.startswith("inc")))
            t += 2*period - (origin+t) % period
        state = state.step(table)
    return trail, None


def replay(table, pc, n, horizon, offset=0, backend="auto", stride=1):
    validate(table, State(pc, n, 0))
    row = seed(n, offset)
    visits, alarm, rows = observe(table, pc, row, horizon, stride)
    windows = [(t, row.start-t, 2*t+len(row.data)) for t in rows]
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != list(rows.values()):
        raise AssertionError("native and packed fields disagree")
    trail, wanted = expected(table, pc, n, horizon)
    d = distances(1+max(max(s.x, s.y) for _, s in trail))
    encoded = [(t, State(s.pc, d[s.x], d[s.y])) for t, s in trail]
    if (visits, alarm) != (encoded, wanted):
        raise AssertionError((visits, alarm, encoded, wanted))
    return mode, trail, alarm, len(rows)


if __name__ == "__main__":
    for name, table, pc, n, limit in [
        ("transfer", TRANSFER, 0, 5, 600),
        ("example3", EXAMPLE3, 0, 0, 128),
        ("example3", EXAMPLE3, 0, 1, 128),
        ("fixed table, raw counter", PROGRAM, ENTRY, 7, 2048),
    ]:
        mode, trail, alarm, rows = replay(table, pc, n, limit, offset=-37)
        print(name, n, mode, len(trail), "boundaries", trail[-1], "alarm", alarm, "rows", rows)
