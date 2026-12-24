"""One physical write launches a second countdown on an ordinary Rule 30 orbit."""

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def pair(code):
    return code & 1, code >> 1


def header(m):
    return "1000111010" + "001010"*(2*m) + "0010101101000"


def boundary(r, u):
    """Two pre-write eastgoing histories. Neither contains the incoming command."""
    a, b = pair(r)
    cells = [a, b] + list(map(int, "101000101000"))
    for t in range(u):
        if t < 6:
            yield cells[0], cells[1]
            cells = [x ^ (y | z) for x, y, z in zip(cells, cells[1:], cells[2:])]
        else:
            yield (a if t % 2 else a ^ b), b


def west(r, k, m):
    """Invert time in packed columns using suffix XOR on every eastgoing ray."""
    u = 8+6*k
    left = 1-4*u
    pin = 24+12*m
    a = b = 0
    for t, (x, y) in enumerate(boundary(r, u)):
        a |= x << t
        b |= y << t
    pattern = header(m)
    mask = (1 << u)-1
    result = []
    for i in range(pin-u-1, left-1, -1):
        j = i+u
        bit = int(pattern[j-1]) if j > 0 else (1-j % 2)
        column = (a | b) | (bit << u)
        width = 1
        while width <= u:
            column ^= column >> width
            width *= 2
        result.append(str(column & 1))
        a, b = column & mask, a
    return "".join(reversed(result))


def install(r, k, m, s, suffix=""):
    """The first nonempty incoming slot is k+1. Suffix digits occupy later slots."""
    if r not in range(4) or s not in range(1, 4) or k < 1 or m < 0 or set(suffix)-set("0123"):
        raise ValueError("invalid receiver, distance, count, command or suffix")
    u = 8+6*k
    span = 2*u+12*len(suffix)+12
    data = list(("001010"*(span//6+1))[:span+1])
    slots = str(r)+"0"*k+str(s)+suffix
    for i, code in enumerate(slots):
        x, y = pair(int(code))
        data[12*i:12*i+2] = [str(x), str(y)]
    return Row(west(r, k, m)+"".join(data)+"1", start=1-4*u, left="10")


def replay(r, k, m, s, suffix="", backend="auto"):
    """Read the receiver, the new word, all count tests and the final time branch."""
    row = install(r, k, m, s, suffix)
    u, n, pin = 8+6*k, 3*m+1, 24+12*m
    source = pin-u
    a, b = pair(r)
    c, d = pair(s)
    bit = a ^ (b | c)
    delay = 4+4*bit
    stop = 4+2*n
    windows = [(t, source+t, 8) for t in range(u+2)]
    windows += [(u, 1, pin), (u, row.start+len(row.data)-1+u, 4)]
    windows += [(u+i, 1, pin-i) for i in range(stop+1)]
    for j in range(n+1):
        t = u+4+2*j
        windows += [(t+dt, 11+2*j, 2) for dt in range(11)]
    windows.sort()
    engine, values = sample(row, windows, backend)
    cells = dict(zip(windows, values))
    for t, expected in enumerate(boundary(r, u)):
        view = cells[t, source+t, 8]
        if tuple(map(int, view[:2])) != expected:
            raise AssertionError(("receiver disturbed", t))
        if 6 <= t <= u-2 and int(view[5]) != (t == u-2):
            raise AssertionError(("wrong contact", t))
    if tuple(map(int, cells[u-1, pin-1, 8][:3])) != (a, b, c):
        raise AssertionError("wrong operands")
    if tuple(map(int, cells[u, pin, 8][:4])) != (bit, 1-b, 1-c, c & d):
        raise AssertionError("wrong first write")
    if int(cells[u+1, pin+1, 8][1]) != b ^ (c & (1-d)):
        raise AssertionError("wrong second write")
    if cells[u, row.start+len(row.data)-1+u, 4] != "1000":
        raise AssertionError("lost final high")
    path = [cells[u+i, 1, pin-i] for i in range(stop+1)]
    if path[0] != header(m)+str(bit):
        raise AssertionError("wrong launch")
    for j in range(n+1):
        t = u+4+2*j
        expect = "01"*(5+j)+"0"*(4*(n-j)+2)+"110"+str(bit)
        if path[4+2*j] != expect:
            raise AssertionError(("lost count or result", j))
        for dt in range(11):
            hit = cells[t+dt, 11+2*j, 2] == "01"
            if hit != (dt >= (delay if j == n else 2)):
                raise AssertionError(("bad release", j, dt))
    return engine, bit, delay, path


def toggle(k, m, suffix="", backend="auto"):
    rows = [install(1, k, m, s, suffix) for s in (2, 3)]
    changes = [i+rows[0].start for i, (a, b) in enumerate(zip(rows[0].data, rows[1].data))
               if a != b]
    if changes != [28+12*m+6*k]:
        raise AssertionError(("more than the remote cell changed", changes))
    engine, a, slow, x = replay(1, k, m, 2, suffix, backend)
    _, b, fast, y = replay(1, k, m, 3, suffix, backend)
    if (a, b, slow, fast) != (1, 0, 8, 4):
        raise AssertionError("unchanged branch")
    for t, (p, q) in enumerate(zip(x, y)):
        if p[:-1] != q[:-1] or p[-1] == q[-1]:
            raise AssertionError(("interrupted leading path", t))
    return engine, changes[0], len(x)-1, slow, fast


def trim(raw):
    j = 0
    while raw.startswith("01", j):
        j += 2
    return raw[j:]


def invert(raw):
    a = b = 0
    output = []
    for bit in reversed(raw):
        a, b = int(bit) ^ (a | b), a
        output.append(str(a))
    return "".join(reversed(output))


def recover(word, pad, bound):
    """External inverse from a normalized word. No calls into the forward run."""
    for age in range(bound+1):
        if word[:10] in ("1000111100", "1000111010"):
            break
        word = trim(invert("0101"+word)[1:])
    else:
        return None
    m = 0
    while word[16+12*m] == "0":
        m += 1
    k = (len(word)-(24+12*m)-29-12*pad)//12
    if k < 1:
        raise ValueError("no valid first count")
    u = 8+6*k
    left = 1-4*u
    full = "01"*(3*u//2)+word
    for _ in range(u):
        full = invert(full)
    return k, m, age, Row(full, start=left, left="10")


def readback(r, k, m, s, suffix, ages, backend="auto"):
    """Verify reconstruction of all literal input cells from each later sample."""
    row = install(r, k, m, s, suffix)
    u = 8+6*k
    windows = [(u+age, 1, row.start+len(row.data)-1+u+age) for age in ages]
    engine, values = sample(row, windows, backend)
    for age, raw in zip(ages, values):
        word = trim(raw)
        if recover(word, len(suffix), age) != (k, m, age, row):
            raise AssertionError(("wrong reconstruction", age))
        if age and recover(word, len(suffix), age-1) is not None:
            raise AssertionError(("early reconstruction", age))
    return engine


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=19)
    parser.add_argument("m", type=int, nargs="?", default=31)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, cell, travel, slow, fast = toggle(args.k, args.m, args.suffix, args.backend)
    print(f"{name}  remote={cell}  write={8+6*args.k}  pin={24+12*args.m}  "
          f"travel={travel}  delay={slow}/{fast}")
