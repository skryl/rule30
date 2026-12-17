"""A five-tick Duet-to-Flare output on the unmodified Rule 30 orbit."""
from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import HEADER, WALL
from research.queue_veto.compare.queue_veto_compare import drive, vote, xor
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Row, binary


def panel():
    """All possible ten-bit words from the high, plus all shield candidates."""
    def outputs(b):
        values = set()
        for tail in range(128):
            x = 391+((b+2*tail) << 10)
            for _ in range(5):
                x ^= x >> 1 | x >> 2
            values.add(x & 255)
        return values
    closed = {(16*x) % 512 for x in outputs(0)}
    words = {4*x for x in outputs(1)}
    chart = []
    for t in range(3, 27):
        chart.append(sorted(words))
        p = 47+39*t-t//2
        if t % 2 == 0 and bit(p-1) == "0":
            if not all((w & 1) == int(bit(p)) for w in words):
                raise AssertionError("lost periodic flank")
        west = int(bit(p-2))+2*int(bit(p-1))
        extended = (4*(w+1024*v)+west for w in words for v in range(4))
        words = {((x ^ (x >> 1 | x >> 2)) >> (1-t % 2)) & 1023 for x in extended}
    return closed, chart


def compile_row(left, right, tape="", cycles=0, extra=0):
    """Each input pin is copied individually. Neither operand is compared."""
    left, right, tape = map(binary, (left, right, tape))
    if len(left) != len(right) or min(cycles, extra) < 0:
        raise ValueError("invalid dimensions")
    n = len(left)
    delay = 143*cycles
    k = 4*n+1+delay+extra
    j = 80+286*k
    t = delay+33*n
    start = 9-143
    target = "".join(bit(18+i+5-(j-9)) if i+5 < j-9 else "0"
                     for i in range(start+t, j-10))
    board = backward(target, tuple(drive(391, 5)))+f"{391:010b}"[::-1]
    for a, b in reversed(list(zip(map(int, left), map(int, right)))):
        board = xor(vote(xor(board, a), a, 1-b), a)
    raw = HEADER+tape
    data = backward(board+"1", tuple(drive(int(raw[::-1], 2), delay)))
    if data[:143] != WALL[::-1] or start+len(data)+delay != j+29*n+1:
        raise AssertionError("bad flank")
    return Row(data[143:]+raw, 9, WALL, "0"), t, j, t+149+572*k


def replay(left, right, tape="", cycles=0, extra=0, backend="auto"):
    row, t, j, due = compile_row(left, right, tape, cycles, extra)
    result = []
    for edit in (None, (t, j)):
        mode, (pin, shield, pulse) = sample(
            row, [(t, j, 1), (t+5, j-9, 9), (t+28, j-19, 10)], backend, flip=edit)
        if int(pin) != (left == right):
            raise AssertionError(("pin", left, right, pin))
        high = (left == right) ^ bool(edit)
        if high and int(pulse[::-1], 2) != 320:
            raise AssertionError(("pulse", pulse))
        if not high and int(shield[::-1], 2) not in (176, 432):
            raise AssertionError(("shield", shield))
        _, event = first(row, "00", due+33, backend, vertical=True, site=2, flip=edit)
        if event != (due if high else None):
            raise AssertionError(("alarm", due, event, high))
        result.append(event)
    return mode, tuple(result)


if __name__ == "__main__":
    for args in (("", ""), ("0", "1"), ("10", "10"), ("0110", "0100", "1101"),
                 ("01", "01", "1011001", 1), ("01", "11", "0100", 1)):
        print(*args, *replay(*args))
