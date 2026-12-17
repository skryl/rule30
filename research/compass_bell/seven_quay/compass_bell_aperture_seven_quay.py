"""The stationary Harbor preparation and its full eastern-word CTS scanner."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.seven_harbor import compass_bell_aperture_seven_harbor as harbor
from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well


def prepare(m, b):
    """Return initial CTS frame and number of inverse command flags."""
    if m < 0 or b not in (0, 1):
        raise ValueError("nonnegative m and binary input required")
    lead = 15*m + 6
    width = lead + 9
    corrections = tuple(
        2 + ((b if j == lead else int(j < width)) ^ int(harbor.CLOCK[j % 15]))
        for j in range(width, 0, -1)
    )
    x = sum((i % 2) << i for i in range(21+lead))
    data = tuple(((x >> i) & 1) + 2*(i == 2) for i in range(max(6, x.bit_length()+3)))
    line = corrections + (3,) + data
    return well.Frame(len(line).bit_length(), 15, line), width


def _next(t):
    return 15 if t == 29 else (t+1) % 560


@lru_cache(maxsize=None)
def _cell(t, a, b, c):
    v = (a ^ (b | c)) & 1
    if b < 2:
        return (v,)
    if c >= 2:
        return (2 + (a == 3),)
    if a >= 2:
        return (a ^ int(harbor.CLOCK[(t+1) % 15]),)
    if t == 27:
        return (-3, -1-v, -4)
    return (2+v,)


@lru_cache(maxsize=None)
def appendant(phase, *, cell=_cell):
    """Use Well's shared scanner kernels and the Quay final pass."""
    p, code = divmod(phase, well.BASE)
    if code < 20 or p % 2 == 0:
        return well.appendant("X", phase)
    t, i = divmod(code-20, 58)
    u = _next(t)
    if i == 1:
        pad = well._dc(u, 0, 0)+2
        return pad, pad, 22+58*u+p
    if i < 10 or (i-10) % 3 != 1:
        return well.appendant("X", phase)
    x, y = divmod((i-10)//3, 4)
    z = (p//2+y) % 4
    output = cell(t, (x-2*z+y) % 4, (x-z) % 4, x)
    return tuple(-1-q if q < 0 else well._dc(u, q, q)+2 for q in output)


def direct(frame, edit=False, *, cell=_cell):
    """Literal passes with only the binary zero runs compressed."""
    k, t, data = frame
    n = 2 << k
    if n > 4096 or len(data) > n//2:
        raise ValueError("use a sufficient clock with k <= 11")
    word = well.tokens(frame)
    elapsed = 0
    pulse = None
    for _ in range(3*(n-1)):
        emitted = []
        for code in word:
            phase = (elapsed+code) % well.PHASES
            if phase < 2:
                if pulse is not None:
                    raise AssertionError("duplicate ticket")
                pulse = well.Pulse(phase, 2+(phase ^ edit), elapsed+code)
                phase ^= edit
            emitted.extend(appendant(phase, cell=cell))
            elapsed += well.width(code)
        word = emitted
    u = _next(t)
    result = well.Frame(k+1, u, tuple((a-30-58*u)//15 for a in word[2*n+1:-1]))
    if tuple(word) != well.tokens(result) or elapsed % well.PHASES:
        raise AssertionError("bad epoch boundary")
    return result, pulse, elapsed


def advance(frame, edit=False, timed=False, *, cell=_cell):
    """Apply the final local pass and optionally count all preceding scans."""
    k, t, data = frame
    result = []
    elapsed = well.cost(frame) if timed else None
    a = b = 0
    pulse = None
    for c in data:
        update = cell(t, a, b, c)
        if len(update) == 3:
            if pulse is not None:
                raise AssertionError("duplicate ticket")
            phase = -1-update[1]
            offset = None
            if timed:
                suffix = well.BASE*(8*(len(data)+2-len(result))+24)
                offset = elapsed-suffix+phase
            pulse = well.Pulse(phase, 2+(phase ^ edit), offset)
            result.append(pulse.next_appended_digit)
        else:
            result.append(update[0])
        a, b = b, c
    result.extend((0, 0))
    return well.Frame(k+1, _next(t), tuple(result)), pulse, elapsed


def replay(m, b, edits, timed=False):
    """The edit mask starts after the m+1 dormant visits."""
    if set(edits)-{"0", "1"}:
        raise ValueError("binary edit mask required")
    frame, _ = prepare(m, b)
    now = 0
    signals = []
    for e in "0"*(m+1)+edits:
        for _ in range(15):
            frame, ticket, cost = advance(frame, e == "1", timed)
            if ticket:
                if timed:
                    ticket = ticket._replace(index=now+ticket.index)
                signals.append(ticket)
            if timed:
                now += cost
    return tuple(signals)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("edits", nargs="?", default="0000")
    parser.add_argument("--m", type=int, default=0)
    parser.add_argument("--bit", type=int, default=1, choices=(0, 1))
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    for i, pulse in enumerate(replay(args.m, args.bit, args.edits, args.timed)):
        print(15*i+13, pulse)
