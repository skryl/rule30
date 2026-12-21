"""Address and run products of five-state programs over layered graphs."""
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.orbits.orbits import sample


def size(n, depth, visits):
    if n < 1 or depth < 0:
        raise ValueError("expected positive width and nonnegative depth")
    return 10*(visits*n)**depth + 1


def command(n, depth, x, z, j, codes, *, mode=0):
    """Return 0, 1 or an edge address (layer, from, to). Reads no data."""
    visits = len(codes[0][2])
    count = size(n, depth, visits)
    if not (0 <= x < n and 0 <= z < n and 0 <= j < count):
        raise ValueError("invalid endpoint or command")
    if j == count-1:
        return 0
    if not 0 <= mode < len(codes):
        raise ValueError("invalid product mode")
    layer = 0
    stride = count-1
    for _ in range(depth):
        stride //= visits*n
        digit, j = divmod(j, stride)
        y, visit = divmod(digit, visits)
        mode = codes[mode][2][visit]
        right = visit % 2
        layer = 2*layer + right
        if right:
            x = y
        else:
            z = y
    token = codes[mode][0][j]
    return (layer, x, z) if token == "X" else int(token)


def run(commands, backend="auto"):
    data = "".join(map(str, commands))
    t = 12 + finger.TICKS*len(data)
    site = -23-2806*len(data)
    row = finger.install(data)
    engine, [value] = sample(row, [(t, site, 1)], backend)
    return engine, t, site, int(value)
