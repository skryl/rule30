"""Read a prescribed Toggle answer history from separated sites of one row."""

from research.march.toggle.march_toggle import install
from research.moving_reel.march_duo.moving_reel_march_duo import PAIR
from research.general.orbits.orbits import sample


def program(answers, a):
    if not answers or set(answers) - {"0", "1"} or a not in (0, 1):
        raise ValueError("expected binary answers and an initial bit")
    gates = []
    for c in map(int, answers):
        gates.append("c" if a == c else "3")
        a = 1-c
    return "".join(gates)


def replay(answers, a=0, b=0, backend="auto", *, full=False):
    """Return the backend, final live pair and one archive bit per command."""
    n = len(answers)
    row = install(program(answers, a), a, b, n, 0, finite=True, full=full)
    t, x = 52+748*n, -26-343*n
    windows = [(670+748*i, -305-343*i, 1) for i in range(n)]
    windows.append((t, x, 24))
    windows.extend((t, t-118-1091*i, 1) for i in range(n))
    name, samples = sample(row, windows, backend)
    assert "".join(samples[:n]) == answers
    for c in map(int, answers):
        a, b = 1-c, b ^ c
    assert int(samples[n][::-1], 2) == PAIR[2*a+b]
    return name, (a, b), "".join(samples[n+1:])


def read(bits, a=0, b=0, backend="auto"):
    """External decoder. Its comparison runs use only the known prefix."""
    if set(bits) - {"0", "1"}:
        raise ValueError("expected binary samples")
    prefix = ""
    for i, cell in enumerate(bits):
        reference = prefix.ljust(len(bits), "0")
        prefix += str(int(cell != replay(reference, a, b, backend)[2][i]))
    return prefix
