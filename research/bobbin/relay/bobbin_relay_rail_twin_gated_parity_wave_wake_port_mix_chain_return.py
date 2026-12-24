"""Replay a terminal half-line attachment and both permanent readout lanes."""

from argparse import ArgumentParser
from subprocess import run
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain as chain
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

wave = chain.port.wave
PLAN = ("stay", "flip", "flip", "stay")


class Return(NamedTuple):
    backend: str
    taps: tuple
    contact: int
    mixing: int
    terminal: int
    padding: int
    recovered: str
    nor: str
    periods: int


def inverse(drive, target, backend="auto"):
    """Tick zero bits immediately west of the moving boundary, in site order."""
    process = run([wave.REPO_ROOT / "preload_fast", backend],
                  input=f"{len(drive)} {drive} {target}\n", check=True,
                  capture_output=True, text=True)
    _, data = process.stdout.splitlines()
    if len(data) != len(target):
        raise AssertionError("incomplete inverse")
    return data


def terminal_row(o, t, d, template):
    """Lanes D-3..D-1 are the actual three reset bits. Recover only farther west."""
    if d < 4 or template[d-3:d] != "110" or int(template[0]) != wave.band(t, 0):
        raise ValueError("incompatible reference")
    h = o+d-2*t
    width = h+908+48*t+84
    count = width-(d-4)
    tile = f"{wave.MASK[t % 4]:028b}"
    goal = (tile*((count+27)//28))[-count:]+template[1:d-3]
    return h, goal


def construct(source, h, tick, target, backend):
    """Inverse from one debit alternative. The other uses exactly this west half."""
    _, boundary = sample(source, [(i, h+i, 2) for i in range(tick)], backend=backend)
    drive = "".join(str(chain.state(pair)) for pair in boundary)
    west = inverse(drive, target, backend=backend)
    q = -908-h+len(west)
    if west[:56] != "".join(str(wave.band(0, q+23-i)) for i in range(56)):
        raise AssertionError("wrong absolute western phase")
    return west


def insert(row, h, west):
    start = h-len(west)
    if not row.start <= h <= row.start+len(row.data):
        raise ValueError("missing launch half")
    tail = "".join(str(wave.band(0, -908-start+24+i)) for i in range(28))
    return Row(west+row.data[h-row.start:], start, tail, row.right)


def reference(taps, backend):
    p = chain.port.write.wake.clock(len(taps)-1)
    s = wave.date(1228)+(524288 if len(taps) == 3 else 1280)
    x = wave.launch(696, 0, 0, (), backend=backend)
    z = 2*wave.date(696)-908
    d = taps[-1]
    _, rows = sample(x, [(t, z-t, d+1) for t in range(s, s+p)], backend=backend)
    for i, row in enumerate(rows):
        if row[d-3:d] == "110":
            return s+i, row, p
    raise AssertionError("missing landing")


def inspect(y, o, d, start, end, pad, p, rounds, expected, backend):
    windows = [(s, o-s+d-4, 8) for s in range(start, end)]
    windows += [(s, o+3-s, d+1) for s in (end, end+p, end+2*p)]
    for j in range(1, rounds+1):
        u = end+2*p*j
        windows += [(s, o-s+d+3, 4) for s in (u, u+3, u+p, u+p+3)]
    _, raw = sample(y, windows, backend=backend)
    strip = raw[:end-start]
    restored = raw[len(strip):len(strip)+3]
    history = raw[len(strip)+3:]
    ops = PLAN+("stay",)*pad
    if strip[0][1:4] != "110":
        raise AssertionError("wrong joining bits")
    for a, b in zip(strip, strip[1:]):
        if chain.step(chain.state(a[4:]), chain.state(a[2:4])) != chain.state(b[4:]):
            raise AssertionError("incorrect physical operation")
    for i, op in enumerate(ops):
        if strip[5+3*i][4:] != "110"+str(expected):
            raise AssertionError("damaged instruction")
        expected = chain.execute(op, expected)
    if restored[0][d-3:] != "110"+str(expected):
        raise AssertionError("damaged terminal instruction")
    if restored[0][:d] != restored[1][:d] or restored[0] != restored[2]:
        raise AssertionError("failed to restore the lower register")
    if int(restored[1][d]) == expected:
        raise AssertionError("no half-period complement")
    for i in range(0, len(history), 4):
        a, b, c, e = history[i:i+4]
        if (a[0], b[3], c[0], e[3]) != tuple(map(str, (expected, 1-expected, 1-expected, expected))):
            raise AssertionError("lost periodic readout")
    return restored[0], history[3][3]


def verify(*, deep=False, rounds=64, backend="auto"):
    if rounds < 1:
        raise ValueError("positive repetition count required")
    engine, taps, o, date, s, arms, words, polarity = chain.sources(deep, backend)
    d = taps[-1]
    u, template, p = reference(taps, backend)
    pad = (s+5+3*len(PLAN)-u) % 4
    ops = PLAN+("stay",)*pad
    t = s+5+3*len(ops)
    h, target = terminal_row(o, t, d, template)
    edge = o-2*s+d
    recovered, nor = "", ""
    for v, w in enumerate(words):
        patch = chain.compile_patch(arms[w, 0], edge, s, ops, backend=backend)
        ref = chain.replace(arms[w, 0], edge-len(patch), patch)
        west = construct(ref, h, t, target, backend)
        for z in (0, 1):
            b = polarity ^ z
            row = chain.replace(arms[w, b], edge-len(patch), patch)
            y = insert(row, h, west)
            _, (contact,) = sample(y, [(date, o-date, d+1)], backend=backend)
            if chain.port.bits(contact, taps[:-1]) != w or int(contact[d]) != b:
                raise AssertionError("bad arithmetic or data load")
            seat, result = inspect(y, o, d, s, t, pad, p, rounds, z & v, backend)
            if seat[:d] != template[:d]:
                raise AssertionError("reference lower register missing")
            recovered += seat[d]
            nor += result
    return Return(engine, taps, date, s, t, pad, recovered, nor, rounds)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="use the third generated tap")
    parser.add_argument("--rounds", type=int, default=64)
    args = parser.parse_args()
    print(verify(deep=args.deep, rounds=args.rounds))


if __name__ == "__main__":
    main()
