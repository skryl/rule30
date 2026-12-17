"""An external, online first-return reader for literal moving Rule 30 rows."""
from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.portico.queue_dial_portico import rail
from research.general.rule30.rule30 import Program


def replay(program, w, visits, backend="auto"):
    """Record a finite prefix, then check all the intermediate ticks independently."""
    if not w or visits < 1:
        raise ValueError("need a live starting command")
    row = initial(program, w)
    r = len(row.data)-2
    # Budget only for the finite replay, using the largest possible appendant.
    depth = max(r+3*(visits-1)+1, r+3*(len(w)+(visits-1)*max(map(len, program.rules)))-1)
    rails = [rail(row, 1 << i)[0] for i in range(r+1, depth+1)]
    low = rails[-1]
    shifts = {r+1+i: x-low for i, x in enumerate(rails)}
    width = len(row.data)-low
    origin = x = step(int(cone(row, low, len(row.data))[::-1], 2))
    record = [x]

    def advance(j, reference):
        nonlocal x
        shift = shifts[j]+1
        while True:
            x = step(x)
            record.append(x)
            if (x ^ reference) >> shift == 0:
                return

    def push(d, bits):
        for b in bits:
            advance(d+2, x)
            if b == "1":
                advance(d+1, x)
            d += 3

    advance(r+1, origin)
    push(r, w)
    length = len(w)
    heard = []
    checks = []
    for n in range(visits):
        if not length:
            raise ValueError("queue exhausted")
        j = r+3*n
        head = 1 ^ ((x ^ origin) >> shifts[j+1] & 1)
        heard.append((len(record), head))
        if n+1 == visits:
            break
        v = program.rules[n % len(program.rules)] if head else ""
        if not v and length >= 2:
            checks.append((len(record), shifts[j+4]))
        advance(j+4, origin)
        length -= 1
        push(j+3+3*length, v)
        length += len(v)

    # Offline checks only. The reader above never consults elapsed time or body.
    tape = w
    expected = []
    for n in range(visits):
        expected.append((1+((body(tape)+2) << (r+3*n)), int(tape[0])))
        tape = tape[1:]+(program.rules[n % len(program.rules)] if tape[0] == "1" else "")
    if heard != expected:
        raise AssertionError("wrong release or raw head")
    windows = [(t, t+low, width) for t in range(1, len(record)+1)]
    mode, literal = sample(row, windows, backend)
    if [int(x[::-1], 2) for x in literal] != record:
        raise AssertionError("native moving strip disagrees")

    # Interventions are diagnostics after the ordinary orbit replay.
    for date, shift in checks:
        end = next(t for t, _ in heard if t > date)
        _, changed = sample(row, windows[date:end], mode, flip=(date, date+low+shift))
        for a, b in zip(literal[date:end], changed, strict=True):
            if a[shift+1:] != b[shift+1:] or a[shift] == b[shift]:
                raise AssertionError("wrong diagnostic guard or decision")
    return mode, heard, len(checks)


if __name__ == "__main__":
    for appendant, w, visits in (("1", "1", 3), ("0", "1", 2), ("", "01", 2), ("10", "1", 2)):
        print(appendant, w, *replay(Program((appendant,)), w, visits))
