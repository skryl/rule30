"""Every-tick local readout on a single slower-than-light Rule 30 path."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.drum.east_lamp.drum_east_lamp import (COPY, ENTRY, GATES, SCRIPT, TURN, compile_inputs,
                            install, literal_sites, packet)
from research.drum.east_lamp_logic.drum_east_lamp_logic import evaluate, plan
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

# Low bit at the westernmost site. These six words are checked in Lean.
MARKS = {
    16988323792634: ("copy", 0), 28842837922600: ("copy", 1),
    9938641800340: ("front", 0), 7857043047595: ("front", 1),
    25513814323259: ("rear", 0), 18038015258838: ("rear", 1),
}
PAIRS = {"copy": "LH", "front": "UV", "rear": "PQ"}


def path(t):
    return -12 - 6*t//13


@dataclass(frozen=True)
class Record:
    mode: str
    polarity: int
    a: int
    b: int
    pin: int
    outgoing: int

    @property
    def literal(self):
        """The initial bit for a sign-calibrated program."""
        return self.pin ^ self.polarity

    @property
    def value(self):
        if self.mode == "copy":
            return self.literal
        if self.mode == "front":
            return self.a ^ (self.b & self.literal)
        return self.outgoing ^ self.polarity


def read(window):
    """Read x-38 through x+86. No input, clock, state or previous sample."""
    if len(binary(window)) != 125:
        raise ValueError("expected the 125-site neighborhood")
    marker = MARKS.get(int(window[:45][::-1], 2))
    if marker is None:
        return None
    return Record(*marker, *(int(window[38+i]) for i in (86, 76, 46, 57)))


def verify_marks():
    """Rebuild the six words and exclude all false subphases."""
    commands = set(SCRIPT[:329]+SCRIPT[335:]+(TURN,)+sum(ENTRY.values(), ())+sum(GATES, ()))
    for mark, (mode, f) in MARKS.items():
        key = PAIRS[mode][0]
        route = ENTRY[key.lower() if f else key][1:]
        stock = int(strip(route)[::-1], 2)
        for a, b, c in product(range(2), repeat=3):
            z = stock | (packet(a, b, c) << 95)
            actual = tuple((_evolve(z, 13*k) >> (76-19*k)) & 524287 for k in range(5))
            if actual != route or (_evolve(z, 32) >> 11) % (1 << 45) != mark:
                raise AssertionError(("marker", mode, f, a, b, c))
        predictions = [(_evolve(mark, 13-r) >> (r+6*r//13)) & 524287 for r in range(13)]
        if [(r, q) for r, q in enumerate(predictions) if q in commands] != [(6, route[3])]:
            raise AssertionError(("false phase", mode, f))
    return len(commands)


def mixed(data, modes, backend="auto"):
    """Compile mixed, zero-wait literal data independent of the eastern bits."""
    if not binary(data) or len(data) != len(modes) or any(mode not in PAIRS for mode in modes):
        raise ValueError("expected one mode per input")
    return compile_inputs(len(data), lambda j, _: int(data[j]), (), backend,
                          tuple(PAIRS[mode] for mode in modes))


def scan(program, a=1, b=1, waits=(), backend="auto", right="0", *, literals=None):
    """Check every tick through the first quiet marker date and every port."""
    program = tuple(program)
    if not program or (waits and len(waits) != len(program)):
        raise ValueError("expected a nonempty program and one wait per slot")
    waits = tuple(waits) if waits else (0,)*len(program)
    # The final gate supplies the finite cone up to the last tested tick.
    row = install(a, b, len(program)+1, right, program=program+(COPY,),
                  waits=waits+(0,), backend=backend)
    through = 7247+8580*len(program)+3900*sum(waits)
    cut = path(through)-38-through
    row = Row(row.data[cut-row.start:], cut, "0", right)
    if literals is not None:
        sites = literal_sites(len(program), waits)
        actual = "".join(str(row[i]) for key, i in zip(program, sites) if key in ENTRY)
        if actual != literals:
            raise AssertionError(("initial literal sites", actual, literals))
    # The expected event list is only for verification. The detector
    # itself is called at every tick with the same size neighborhood.
    expected = []
    port = {}
    start = 0
    for key, wait in zip(program, waits):
        if key in ENTRY:
            mode, pair = next((m, p) for m, p in PAIRS.items() if key.upper() in p)
            c, f = pair.index(key.upper()), int(key.islower())
            d = c ^ f
            expected.append((7247+start, Record(mode, f, a, b, c, c ^ (a & b))))
            value = {"copy": d, "front": a ^ (b & d), "rear": d ^ (a & b)}[mode]
        else:
            value = (key >> (2*a+b)) & 1
        port[10452+start] = value
        a, b = b, value
        start += 8580+3900*wait
    windows = []
    for t in range(through+1):
        windows.append((t, path(t)-38, 125))
        if t in port:
            windows.append((t, path(t)+517, 1))
    name, samples = sample(row, windows, backend)
    seen, ports = [], []
    for (t, _, width), window in zip(windows, samples):
        if width == 1:
            if int(window) != port[t]:
                raise AssertionError(("port", t, window, port[t]))
            ports.append(window)
        elif (record := read(window)) is not None:
            seen.append((t, record))
    if seen != expected:
        raise AssertionError(("every-tick mismatch", seen, expected))
    return name, through, tuple(seen), "".join(ports)


def coupled(data, control, a=1, b=1, backend="auto", right="0"):
    """The second pulse reads the unmasked first result and a literal control."""
    if not binary(data) or len(data) != len(binary(control)):
        raise ValueError("expected equally long nonempty input and control words")
    stock = "".join(d+v for d, v in zip(data, control))
    program = mixed(stock, ("rear", "front")*len(data), backend)
    name, through, seen, ports = scan(program, a, b, backend=backend, right=right, literals=stock)
    reports = [(t, r.b, r.literal) for t, r in seen if r.mode == "front"]
    reference = []
    for j, (d, v) in enumerate(zip(map(int, data), map(int, control))):
        z = d ^ (a & b)
        reference.append((15827+17160*j, z, v))
        a, b = z, b ^ (z & v)
    if reference != reports:
        raise AssertionError(("control and answer", reports, reference))
    return name, through, "".join(program), tuple(reports), ports


def tables(data, control, codes, a=1, b=1, backend="auto", right="0"):
    """Read any sequence of ternary truth tables with one detector."""
    if not binary(data) or len(binary(control)) != len(data) or len(codes) != len(data):
        raise ValueError("expected one table, input and control per group")
    stock = "".join(d+v for d, v in zip(data, control))
    pairs = tuple(x for code in codes for x in plan(code)+("UV", "PQ"))
    source = iter(map(int, stock))
    program = compile_inputs(len(pairs), lambda j, _: next(source), (), backend, pairs)
    name, through, seen, ports = scan(program, a, b, backend=backend, right=right, literals=stock)
    reports = [(t, r.b, r.literal) for t, r in seen if r.mode == "rear"]
    reference = []
    for j, (code, d, v) in enumerate(zip(codes, map(int, data), map(int, control))):
        z = evaluate(code, a, b, d)
        delta = evaluate(code, a, b, 0) ^ evaluate(code, a, b, 1)
        reference.append((41567+42900*j, z, v))
        if int(ports[5*j+3]) != z:
            raise AssertionError(("single-cell result", j, ports, z))
        a, b = z, v ^ (z & delta)
    if reference != reports:
        raise AssertionError(("table and control", reports, reference))
    display = "".join(key if isinstance(key, str) else f"{key:x}" for key in program)
    return name, through, display, tuple(reports), ports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("control")
    parser.add_argument("--a", type=int, choices=(0, 1), default=1)
    parser.add_argument("--b", type=int, choices=(0, 1), default=1)
    parser.add_argument("--right", default="0")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--tables", dest="codes", nargs="+", type=lambda text: int(text, 16),
                        help="one hexadecimal ternary table per bit, e.g. e8 for majority")
    args = vars(parser.parse_args())
    if args["codes"] is None:
        del args["codes"]
        name, through, code, reports, ports = coupled(**args)
    else:
        name, through, code, reports, ports = tables(**args)
    print(name, "program", code, "through tick", through, "ports", ports)
    print("tick    path    answer control")
    for t, z, v in reports:
        print(f"{t:5} {path(t):7} {z:7} {v:7}")
