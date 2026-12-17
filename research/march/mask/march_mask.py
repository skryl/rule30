"""An independent input bit meets a returning gate answer at one cell."""

from research.march.toggle.march_toggle import install
from research.moving_reel.march_duo.moving_reel_march_duo import PAIR
from research.general.orbits.orbits import sample


def replay(program, masks, a, b, backend="auto", *, full=False):
    n = len(masks)
    row = install(program, a, b, n, 0, finite=True, full=full, masks=masks)
    windows, expect, controls = [], [], []
    for i, v in enumerate(map(int, masks)):
        t, x = 52+748*i, -26-343*i
        c = int(program[i % len(program)], 16) >> (2*a+b) & 1
        d = c ^ v
        windows.extend([(t+26, x-1, 1), (t+52, x-14, 1), (t+618, x-279, 1)])
        expect.extend(map(str, [a, b, d]))
        controls.append(str(d))
        a, b = 1-c, b ^ d
    t = 52+748*n
    windows.append((t, -26-343*n, 24))
    windows.extend((t, t-975-1091*i, 1) for i in range(n))
    name, data = sample(row, windows, backend)
    assert data[:3*n] == expect
    assert int(data[3*n][::-1], 2) == PAIR[2*a+b]
    return name, "".join(controls), (a, b), "".join(data[3*n+1:])
