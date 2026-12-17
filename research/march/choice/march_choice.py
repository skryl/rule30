"""Compare a finite autonomous Triad visit with a literal-write receiver."""

from research.march.toggle.march_toggle import install
from research.moving_reel.march_duo.moving_reel_march_duo import PAIR
from research.general.orbits.orbits import sample
from research.penta.triad.penta_triad import alert, emit, toggle


def queries(program, word, probes):
    """No carry simulation. Each probe is a child index and a desired token."""
    for t in word:
        table = [emit(program, q, t) for q in (False, True)]
        for i, target in probes:
            if i not in range(3):
                raise ValueError("child index must be 0, 1 or 2")
            x, y = [int((a[i] if i < len(a) else None) == target) for a in table]
            yield x, y, y
        yield int(alert(program, t)), 0, int(toggle(program, t))


def replay(script, q, backend="auto", *, wired=False):
    """The receiver reads the generated bit before an optional diagnostic flip."""
    data = list(script)
    if not data or q not in (0, 1) or any(x not in (0, 1) for r in data for x in r):
        raise ValueError("supply a nonempty query list and binary inputs")
    bits = [int(b) for x, y, z in data for b in (x, y, x, z)]
    n = len(bits)
    gates = "5316" if wired else "5343"
    masks = None if wired else "".join(map(str, bits))
    row = install(gates, 0, int(q), n, 0, finite=not wired, masks=masks)
    windows, flips, expected = [], [], []
    a, b = 0, int(q)
    for j, v in enumerate(bits):
        t, x = 670+748*j, -305-343*j
        c = (int(gates[j % 4], 16) >> (2*a+b)) & 1
        windows.append((t, x, 1))
        expected.append(str(c if wired else c ^ v))
        if wired and c != v:
            flips.append((t, x))
        a, b = 1-c, b ^ (v if wired else c ^ v)
    windows.append((52+748*n, -26-343*n, 24))
    name, samples = sample(row, windows, backend, flips=flips)
    assert samples[:-1] == expected
    assert int(samples[-1][::-1], 2) == PAIR[2*a+b]
    answers = [int(x) for x in samples[3 if wired else 2:-1:4]]
    for answer, (x, y, z) in zip(answers, data):
        assert answer == (y if q else x)
        q ^= y ^ z
    assert q == b and len(answers) == len(data)
    return name, answers, b
