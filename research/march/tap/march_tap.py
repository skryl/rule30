"""Causal write tests on the same initial Toggle row."""

from research.march.toggle.march_toggle import install
from research.moving_reel.march_duo.moving_reel_march_duo import PAIR
from research.general.orbits.orbits import sample


def replay(program, a, b, n, backend="auto", *, changes=(), delay=0):
    """Change listed arms only. Sample each arm before its optional edit."""
    if n <= 0 or not program or set(program) - {"c", "3"}:
        raise ValueError("supply copy/complement gates and a positive round count")
    if len(set(changes)) != len(changes) or any(i < 0 or i >= n for i in changes):
        raise ValueError("supply distinct command indices in the run")
    row = install(program, a, b, n, delay)
    period, shift = 748+52*delay, 343+26*delay
    tick, origin = 52+period*n, -26-shift*n
    windows, flips, raw, applied = [], [], [], []
    for j in range(n):
        t, x = 52+period*j, -26-shift*j
        site = t+period-130, x-shift+64
        windows.extend([(t+26, x-1, 1), (t+52, x-14, 1), (*site, 1)])
        c = a ^ (program[j % len(program)] == "3")
        raw.extend(map(str, [a, b, c]))
        if j in changes:
            flips.append(site)
        d = c ^ (j in changes)
        applied.append(str(d))
        a, b = 1-c, b ^ d
    windows.append((tick, origin, 24))
    windows.extend((tick, origin+194+(n-1-j)*(period+shift), 1) for j in range(n))
    name, data = sample(row, windows, backend, flips=flips)
    assert data[:3*n] == raw
    assert int(data[3*n][::-1], 2) == PAIR[2*a+b]
    return name, "".join(applied), (a, b), "".join(data[3*n+1:])
