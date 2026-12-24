"""Head and exhaustion at entry, then a one-way deletion.

All sensors, finite states and the rear sweep are read-only observers.
The queue and absolute ages are consulted only in the independent checks.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import push


def update(planes, pulse):
    """One finite state per side in four parallel bit planes, 12 wraps to 5."""
    a, b, c, d = planes
    u, v, w = pulse & a, pulse & a & b, pulse & a & b & c
    return a ^ pulse, b ^ u, c ^ v, d ^ w ^ (pulse & c & d)


def decode(old, state):
    if state == (4 if old is False else 1):
        return None
    return state % 8 == (0 if old is False else 4)


@dataclass(frozen=True)
class Visit:
    tick: int
    slot: int
    marker: int
    state: int
    head: bool | None
    contact: int | None
    release: int | None
    rear: int


def observe(row, program, word, visits, west, stride):
    size = len(row.data)
    rear = 1 << (size-2)
    seed = 2*rear
    field = int(cone(row, -west, size)[::-1], 2)
    refs = sum(bit(77+38*(i//2)-i%2) << (west-1-i) for i in range(west))
    mask = (1 << west)-1
    right = sum(1 << i for i in range(1, west, 2))
    planes = (0, 0, 0, 0)
    t = cap = upper = lower = ready = mismatches = 0
    log, history = [], {}

    def tick():
        nonlocal t, field, cap, upper, lower, planes, ready, mismatches
        field = step(field)
        t += 1
        if t % stride == 0:
            history[t] = field
        # Read the eastern patch once on the setup diagonal. Each
        # following flag then compares physical bits on one column.
        i = seed-t
        if 0 <= i < size:
            cap |= (field >> west) & (1 << i)
        before = ((lower >> 1) | ((upper & 1) << (west-1))) & right
        upper = ((upper >> 1) | (1 << (size-1))) & ~((field >> west) ^ cap)
        # At every pair the eastern side receives the incoming flag.
        # Its own result supplies the western side on this same tick.
        match = mask ^ ((field & mask) ^ refs)
        first = before & match
        incoming = before | (first >> 1)
        lower = incoming & match
        mismatches = incoming ^ lower
        ready >>= 2
        if t >= 1+seed:
            ready |= 3 << (west-2)
        planes = update(planes, ready & lower)

    def sweep(width, laps):
        for _ in range(width*laps):
            tick()

    def locate(marker, install=False):
        pair = marker//2
        while 2*pair < west:
            history[t] = field
            changes = (field ^ refs) if install else mismatches
            for m in (2*pair, 2*pair+1):
                if (install or marker < m) and changes >> (west-1-m) & 1:
                    return m
            tick()
            pair += 1
        raise OutOfView

    tick()
    sweep(rear, 1)
    marker = locate(0, install=True)
    sweep(rear, 1)
    rear = push(rear, word, sweep)
    slot, old = 0, None
    for _ in range(visits):
        entry = t
        history[t] = field
        state = sum(((lane >> (west-1-marker)) & 1) << i for i, lane in enumerate(planes))
        head = decode(old, state)
        if head is None:
            log.append(Visit(t, slot, marker, state, None, None, None, rear))
            break
        dest = locate(marker)
        contact = t
        pulses = 1 if head else 3
        while pulses:
            tick()
            if lower >> (west-1-dest) & 1:
                pulses -= 1
                history[t] = field
        log.append(Visit(entry, slot, marker, state, head, contact, t, rear))
        old, marker = head, dest
        if head:
            rear = push(rear, program.rules[slot], sweep)
        slot = (slot+1) % len(program.rules)
    history[t] = field
    return log, history


def replay(program, word, visits, backend="auto", west=16, stride=1):
    if min(visits, west, stride) < 1:
        raise ValueError("expected positive visits, viewport and stride")
    west += west % 2
    row = initial(program, word)
    while True:
        try:
            records, history = observe(row, program, word, visits, west, stride)
            break
        except OutOfView:
            west *= 2
    # The native runner independently evolves the literal row. At
    # stride one this checks every cell used by every relay stage.
    windows = [(s, s-west, west+len(row.data)) for s in history]
    mode, actual = sample(row, windows, backend)
    if [int(bits[::-1], 2) for bits in actual] != list(history.values()):
        raise AssertionError("native strip differs")
    h0 = 1 << (len(row.data)-2)
    for n, (record, (slot, v)) in enumerate(zip(records, program.states(word, visits-1), strict=True)):
        h = h0 << (3*n)
        now = 1+h*(body(v)+2)
        if record.tick != now+record.marker//2 or record.slot != slot or record.rear != h << (3*len(v)):
            raise AssertionError("incorrect entry")
        factor = 4 if n and records[n-1].head is False else 1
        total = factor*(body(v)//2+1)
        if record.state != (total if total <= 4 else 5+(total-5)%8):
            raise AssertionError("incorrect pulse counter")
        if record.head != (v[0] == "1" if v else None):
            raise AssertionError("incorrect decision")
        if v:
            if record.release != record.contact + (8 if record.head else 10)*h:
                raise AssertionError("incorrect release")
            if n+1 < len(records):
                dest = records[n+1].marker
                if dest <= record.marker or record.contact != now + dest//2:
                    raise AssertionError("incorrect contact")
    return mode, records, len(history)


if __name__ == "__main__":
    for table, w in [(("",), ""), (("",), "10"), (("0",), "1"), (("1",), "1")]:
        print(table, repr(w), *replay(Program(table), w, 3))
