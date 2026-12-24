"""Check adjacent moving lines serving a sequence of generated gates."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_wire as wire
from research.general.orbits.orbits import sample


class Gate(NamedTuple):
    control: int
    operand: int
    emitted: int


class Run(NamedTuple):
    backend: str
    start: int
    taps: tuple
    odd_phases: tuple
    tables: tuple
    altered_site: int


def operations(rows, taps):
    """Four adjacent right movers observed at every tick of an entire frame."""
    out = []
    for d in taps:
        e, p = divmod(d, 2)
        a, guard, b = map(int, rows[e][p:p+3])
        c, copy = int(rows[e+1][p]), int(rows[e+1][p+2])
        if guard or c != a ^ b or copy != 1-b:
            raise AssertionError("gating or operand copy failed")
        out.append(Gate(a, b, c))
    for u, v in zip(rows, rows[1:]):
        if (v[0] != u[0]) != ("1" in u[1:3]) or (v[1] != u[1]) != ("1" in u[2:]):
            raise AssertionError("broken eastward characteristic")
    return tuple(out)


def parity_tables(frames, rank):
    """Tabulate controls by every earlier operand and by every earlier result."""
    size = 1 << rank
    if len(frames) != size*2:
        raise ValueError("one full cycle required")
    outputs = []
    for select in range(1 << rank):
        table = {}
        for frame in frames:
            i = sum((gate.emitted if select >> j & 1 else gate.operand) << j
                    for j, gate in enumerate(frame[:rank]))
            g = frame[rank]
            if (i, g.operand) in table:
                raise AssertionError("repeated input vector")
            table[i, g.operand] = g.control
        if any(table[i, 0] != table[i, 1] for i in range(size)):
            raise AssertionError("control changed with its own operand")
        outputs.append("".join(str(table[i, 0]) for i in range(size)))
    if len({word.count("1") % 2 for word in outputs}) != 1:
        raise AssertionError("delay-dependent parity")
    return tuple(outputs)


def verify(*, deep=False, backend="auto"):
    wake = wire.write.wake
    base, index, program = wake.EXAMPLES[0]
    x = wake.wave.launch(base, index, 0, program, backend=backend)
    release = wake.wave.date(base)
    o = 2*release-908
    levels, span, wait = (3, 214256, 524288) if deep else (2, 144, 1280)
    t = release+wait
    size = 4 << levels
    probe = [(s, o-s, span+1) for s in range(t, t+3*wake.clock(levels-1)+1)]
    _, raw = sample(x, probe, backend=backend)
    taps = wire.write.audit(raw, levels)
    # Right-moving lines start two sites west of the westward frame origin.
    # Every one-tick delay moves the initial intercept two cells west.
    first = o-2*t-2
    duration = taps[-1]//2+2
    scans = [(s, s+first-2*size, 2*size+4) for s in range(t, t+duration+size)]
    engine, data = sample(x, scans, backend=backend)
    paths, gates = [], []
    for r in range(size):
        left = 2*(size-r)
        rows = [w[left:left+4] for w in data[r:r+duration]]
        paths.append(rows)
        gates.append(operations(rows, taps))

    good, truth = [], []
    for i, d in enumerate(taps):
        p = 4 << i
        e, lane = divmod(d, 2)
        for r in range(size-p):
            a, b = paths[r], paths[r+p]
            if (a[:e] != b[:e] or a[e][:lane+2] != b[e][:lane+2]
                    or a[e][lane+2] == b[e][lane+2]):
                raise AssertionError("new operand did not split identical earlier histories")
        tables = [parity_tables(gates[r:r+2*p:4], i) for r in range(4)]
        odd = tuple(r for r in range(4) if tables[r][0].count("1") % 2)
        if not odd:
            raise AssertionError("no odd phase")
        good.append(odd)
        truth.append(tables[odd[0]])
    # One changed initial site must reverse every control and answer on a lane,
    # preserving every operand. Check at all intervening ticks too.
    lane = taps[-1] % 2
    r = good[-1][0]
    site = first-2*r+lane
    y = wire.alternative(x, site)
    probes = [(s, s+site, 4-lane) for s in range(t+r, t+r+duration)]
    _, altered = sample(y, probes, backend=backend)
    for u, v in zip(paths[r], altered):
        if v[0] == u[lane] or v[1:] != u[lane+1:]:
            raise AssertionError("contrast did not follow the selected line")
    return Run(engine, t, taps, tuple(good), tuple(truth), site)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="track through the third tap")
    print(verify(deep=parser.parse_args().deep))


if __name__ == "__main__":
    main()
