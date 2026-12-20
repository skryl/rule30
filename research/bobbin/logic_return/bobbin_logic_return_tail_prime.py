"""Independently check five-state passive words with open trit continuations."""

from functools import cache

Q = "200212201220"
PATTERNS = ("20012201220122002121201212", "2002121212220", "212012",
            "200202000202", "20020200212")
FIELDS = ((14, 0x3E28), (20, 0xF8BA8), (34, 0x3E2F18BA8),
          (48, 0xF8BC62F18BA8), (62, 0x3E2F18BC62F18BA8))
X = "222212112222212121212112"
Y = "212312044121112212112" + X + X


def _tick(raw, mask, trit):
    return (raw ^ ((raw << 1) | (raw << 2) | ((1 << trit) - 1))) & mask


def _end(raw, width):
    return min(raw >> (width - 2), 2)


def _feed(width, raw, trace):
    mask = (1 << width) - 1
    result = []
    for q in trace:
        result.append(_end(raw, width))
        raw = _tick(raw, mask, q)
    return tuple(result), raw


@cache
def _continuations():
    """All length-five trit traces from their full ten-cell light cones."""
    legal = {}
    for raw in range(1 << 10):
        trace, _ = _feed(10, raw, (0,) * 5)
        legal.setdefault(trace[:4], set()).add(trace[4])
    return legal


@cache
def _open(width, word, prior):
    """Compute a guaranteed output prefix, leaving all later input unspecified."""
    mask = (1 << width) - 1
    # For a requested output at tick t, only the first
    # max(0, t+1-width//2) unspecified trits can reach the end.
    # Past that cut the legal-history state can be discarded.
    out = []
    possible = {(word, prior)}
    legal = _continuations()
    for t in range(30):
        if t >= width // 2:
            possible = {(_tick(x, mask, q), state[1:] + (q,))
                        for x, state in possible for q in legal[state]}
        after = min(t, width // 2 - 1)
        values = set()
        for raw, _ in possible:
            x = raw
            for _ in range(after):
                x = _tick(x, mask, 0)
            values.add(_end(x, width))
            if len(values) > 1:
                return tuple(out)
        out.append(values.pop())
    return tuple(out)


def _piece(width, raw, src):
    if len(src) < 4:
        raise ValueError("short incoming trace")
    prefix, final = _feed(width, raw, src)
    return prefix + _open(width, final, src[-4:])


@cache
def advance(tile, marker):
    """Strip leading whole clock pulses, preserving a live marker prefix."""
    width, raw = FIELDS[tile]
    src = tuple(map(int, marker))
    while width > 22:
        src = _piece(16, raw & 65535, src)
        raw >>= 16
        width -= 16
    out = "".join(map(str, _piece(width, raw, src)))
    gain = 0
    while out.startswith(Q):
        gain += 1
        out = out[len(Q):]
    return gain, out


def route(word, state):
    """Replay an entire command solely via ordinary local updates."""
    if state not in range(5) or set(word) - set("01234"):
        raise ValueError("invalid state or field")
    marker = PATTERNS[state]
    delay = 0
    for tile in word:
        cost, marker = advance(int(tile), marker)
        delay += cost
    for j, target in enumerate(PATTERNS):
        if marker.startswith(target):
            return j, delay
    raise ValueError("word did not return a complete marker")


def check():
    clock = tuple(map(int, Q))
    for width, raw in FIELDS:
        if _feed(width, raw, clock) != (clock, raw):
            raise ValueError("clock did not return")
    start = tuple(map(int, PATTERNS[2]))
    if _feed(12, 2884, (0,) * 6)[0] != start:
        raise ValueError("wrong initial register")
    if [i for i, marker in enumerate(PATTERNS) if marker[2] == "2"] != [2]:
        raise ValueError("incorrect readout")
    return tuple(tuple(route(w, j) for j in range(5)) for w in (X, Y))


if __name__ == "__main__":
    for name, rows in zip("XY", check()):
        print(name, "destination, pulse gain", rows)
