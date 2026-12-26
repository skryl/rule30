"""Replay a physical dot product, reordered reads and the subsequent gate chain."""

from argparse import ArgumentParser
from functools import cache
from pathlib import Path
from re import findall
from typing import NamedTuple

from research.general.complexity.live_select import Panel
from research.general.complexity.stride_script import guarded
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.lamp_stop import carrier29_rim_duet_dial as dial
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Launch(NamedTuple):
    row: Row
    boot: int
    tick: int
    ray: int


def _load(bits, left, right, prepared):
    """The initializer prints literal slots and fixed instruction fields."""
    if len(binary(left)) != len(binary(right)):
        raise ValueError("two equally long words required")
    slots = binary(bits)+"0"*(-len(bits) % 7)
    east = dial.pair.counter.board(slots)
    g = dial.route.GATE
    code = dial.route.fan.PAD*2 + dial.route.fan.FAN[1] + g[0]
    code += "".join(g[int(x)]+g[1]+g[int(y)]+dial.pair.USE+g[0]
                    for x, y in zip(left, right, strict=True))
    code += dial.pair.RELEASE + dial.route.fan.PAD*2
    phase = 23+5*len(slots)
    boot = 6+488*len(slots)
    tick = boot+3157+2636*len(left)
    ray = 5058+3533*len(left)
    payload = prepared+f"{dial.checker.CONVERTER:0589b}"
    west = dial.bridge._undo(payload, phase+code.count("0"), tick, False)
    strip = dial.pair.field(code, phase % 29)
    if len(west)+len(strip) != ray-2+len(prepared):
        raise AssertionError("wrong western width")
    row = Row(west+strip+east.data, 1-ray-len(prepared), "0", east.right)
    return Launch(row, boot, tick, ray)


def launch(bits, left, right, panel):
    return _load(bits, left, right, panel.patch()[2:])


def emit(s, a, b, d, wait):
    """Decode the two alternatives using the four cells before the wait."""
    for _ in range(wait):
        s, a, b, d = 1-s, 1-a, b ^ (s | a), d ^ (a | b)
    return d ^ (s & (a == b))


def replay(bits, left, right, panel, backend="auto", steps=12):
    x, boot, tick, ray = launch(bits, left, right, panel)
    if steps < 0:
        raise ValueError("negative number of gates")
    g, z, u, v, w = panel
    old = bits.count("1")
    total = old+sum(int(a) & int(b) for a, b in zip(left, right, strict=True))
    probes = [(boot+1019+29*j, boot+1019+29*j-1494, 1) for j in range(old+1)]
    first = 1 ^ u ^ (g if total else z)
    second = u ^ (z if total else g)
    write = 1 ^ v ^ (int(total > 0) & (1-first))
    taps = [(0, 33, z ^ g), (193, 35, v ^ (g & u)),
            (277, 36, w ^ (u if g & z else v)),
            (477, 34, first), (479, 34, second),
            (479, 33, z ^ g ^ int(total > 0)), (481, 35, write)]
    probes += [(tick+t, tick+t-ray-i, 1) for t, i, _ in taps]
    start = tick+481
    width = 3*steps+2
    limit = 8*steps+16
    keys = [(start+j, start+j-ray-35-3*steps, width) for j in range(limit)]
    engine, raw = sample(x, probes+keys, backend)
    expected = ["0"]*old+["1"]+[str(b) for _, _, b in taps]
    if raw[:len(probes)] != expected:
        raise AssertionError((raw[:len(probes)], expected))
    rows = raw[len(probes):]
    t, answer = 0, write
    trace = []
    for j in range(steps):
        i = 3*(steps-j)
        s, a, b, d = (int(rows[t][i-k]) for k in range(4))
        if s != answer:
            raise AssertionError("disconnected result")
        wait = 0
        while t+wait < limit and rows[t+wait][i+1] == "1":
            wait += 1
        if t+wait+2 >= limit:
            raise ValueError("the diagnostic sample is too short")
        table = tuple(emit(c, a, b, d, wait) for c in (0, 1))
        answer = table[s]
        trace.append((s, wait, table, answer))
        t += wait+2
        if int(rows[t][i-3]) != answer:
            raise AssertionError((j, trace[-1]))
    return engine, total, (first, second, write), trace


@cache
def cards():
    """The Lean certificate is also the source of the physical strip and waits."""
    path = Path(__file__).resolve().parents[3]/"Rule30/SuccinctBalanceCheckCards.lean"
    body = path.read_text().split("def cards :")[1].split("def card (")[0]
    rows = [(int(p), int(w)) for p, w in findall(r"\((\d+),(\d+)\)", body)]
    if len(rows) != 256:
        raise ValueError("incomplete table of programs")
    return tuple(rows)


def program(bits, left, right, code):
    if not 0 <= code < 256:
        raise ValueError("expected one program byte")
    p, _ = cards()[code]
    prepared = dial.bridge._restore(f"{p:053b}", 453, "12", False)
    return _load(bits, left, right, prepared)


def four(bits, left, right, code, backend="auto"):
    x, boot, tick, ray = program(bits, left, right, code)
    addr, wait_code = cards()[code]
    waits = [(wait_code >> (4*j)) & 15 for j in range(4)]
    # Every sample is fixed by input lengths and the program byte.
    t = tick+481
    length = 8+sum(waits)
    old = [(boot+1019+29*j, boot+1019+29*j-1494, 1) for j in range(len(bits)+1)]
    initial = (tick+453, tick+453-ray-52, 53)
    reads = [(t+d, t+d-ray-52, 14) for d in range(length+1)]
    engine, raw = sample(x, old+[initial]+reads, backend)
    weight = bits.count("1")
    if raw[:weight+1] != ["0"]*weight+["1"] or int(raw[len(old)], 2) != addr:
        raise AssertionError("counter or program strip changed")
    rows = [r[::-1] for r in raw[len(old)+1:]]
    total = weight+sum(int(a) & int(b) for a, b in zip(left, right, strict=True))
    states, d = [int(total > 0)], 0
    for j, delay in enumerate(waits):
        k = 1+3*j
        s, a, b, target = map(int, rows[d][k:k+4])
        if states[-1] != s:
            raise AssertionError("selector mismatch")
        guards = "".join(r[k-1] for r in rows[d:d+delay+1])
        if guards != "1"*delay+"0":
            raise AssertionError((code, j, "wrong opening", guards))
        entry = (code >> (6-2*j)) & 3
        lo, hi = (emit(c, a, b, target, delay) for c in (0, 1))
        if 2*lo+hi != entry:
            raise AssertionError((code, j, "wrong entries", lo, hi))
        d += delay+2
        states.append((lo, hi)[s])
        if int(rows[d][k+3]) != states[-1]:
            raise AssertionError("failed physical transfer")
    return engine, t+length, states


def messages(ops):
    """Return two three-bit words per instruction. Entries are 2*lo+hi."""
    out = []
    for entry in ops:
        if entry not in range(4):
            raise ValueError("expected tables numbered 0 to 3")
        lo, hi = divmod(entry, 2)
        out.extend((1+2*(lo ^ hi)+4*(lo & (1-hi)), 1+2*(lo & hi)))
    return out


def load_stream(bits, left, right, ops, backend="auto"):
    """The same west field supplies both possible inputs to the moving pair."""
    stream = messages(ops)
    n = 2+3*len(stream)
    raw = f"{guarded(stream)<<2:0{n}b}"
    before = preload(raw, 1, "0", backend)
    prepared = preload(before, 453, "12", backend)
    return _load(bits, left, right, prepared)


def scroll(bits, left, right, ops, backend="auto"):
    ops = tuple(ops)
    x, _, tick, ray = load_stream(bits, left, right, ops, backend)
    commands = messages(ops)
    t = tick+454
    a = t-ray
    # Resolve the actual state and all three cells encoding each half-command.
    windows = [(t+2*j, a-j-4, 5) for j in range(len(commands))]
    windows.append((t+4*len(ops), a-2*len(ops)-1, 2))
    engine, raw = sample(x, windows, backend)
    count = bits.count("1")+sum(int(l) & int(r) for l, r in zip(left, right, strict=True))
    states = [int(count > 0)]
    for j, entry in enumerate(ops):
        lo, hi = divmod(entry, 2)
        s = states[-1]
        first, second = (int(raw[2*j+k], 2) for k in (0, 1))
        intermediate = (lo ^ hi)*(1+2*(s ^ lo))
        if first != 4*commands[2*j]+s or second != 4*commands[2*j+1]+intermediate:
            raise AssertionError((j, s, first, second, entry))
        states.append((lo, hi)[s])
    if int(raw[-1], 2) != states[-1]:
        raise AssertionError((raw[-1], states[-1]))
    return engine, t, a, states


# Low digit of a gate number is the reply for a=b=0. Each character
# represents a shielded triple, in increasing order of arrival.
PAIR_WORDS = (
    "72114771", "777527177", "7527177", "7211417171",
    "7327177", "7171", "717177", "71752177",
    "717527177", "77", "7777", "732177",
    "7211417777", "752177", "77752177", "72114177",
)


def load_pair(bits, left, right, b, ops, backend="auto"):
    if b not in (0, 1) or any(op not in range(16) for op in ops):
        raise ValueError("expected a stored bit and four-bit truth tables")
    stream = [int(c) for op in ops for c in PAIR_WORDS[op]]
    width = 6+3*len(stream)
    raw = (guarded(stream) << 6) + 12 + 16*b
    before = preload(f"{raw:0{width}b}", 1, "0", backend)
    prepared = preload(before, 453, "12", backend)
    return _load(bits, left, right, prepared)


def pair_program(bits, left, right, b, ops, backend="auto"):
    """Read all six sites at every instruction boundary."""
    ops = tuple(ops)
    row, _, tick, ray = load_pair(bits, left, right, b, ops, backend)
    start = tick+454
    a = int("1" in bits or any(i == j == "1" for i, j in zip(left, right, strict=True)))
    windows, states, turns = [], [(a, b)], 0
    for op in ops:
        windows.append((start+2*turns, start-ray-turns-5, 6))
        a = op >> (a+2*b) & 1
        b &= 1-(op.bit_count() & 1)
        states.append((a, b))
        turns += len(PAIR_WORDS[op])
    windows.append((start+2*turns, start-ray-turns-5, 6))
    engine, raw = sample(row, windows, backend)
    for j, (r, (a, b)) in enumerate(zip(raw, states, strict=True)):
        if int(r, 2) != 12+a+16*b:
            raise AssertionError((j, r, a, b))
    return engine, start+2*turns, states


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["auto", "avx512", "avx2"], default="auto")
    parser.add_argument("--all", action="store_true", help="test all 256 programs")
    args = parser.parse_args()
    for data in [("", "", ""), ("0", "1", "1"), ("11", "011", "110")]:
        print(data, replay(*data, Panel(1, 0, 0, 1, 1), args.backend))
    for k in ("0", "1"):
        engine, t, a, values = scroll("0", "1", k, [1, 2, 2, 1, 0, 3]*171, args.backend)
        print(engine, "first tick", t, "site", a, "verified", len(values)-1, "instructions")
    for op in range(16):
        for a in ("0", "1"):
            for b in (0, 1):
                engine, _, _ = pair_program("0", "1", a, b, [op], args.backend)
    for a in ("0", "1"):
        for b in (0, 1):
            engine, t, states = pair_program("0", "1", a, b, [6, 5, 9, 10]*64+[8], args.backend)
    print(engine, "verified 16 binary gates and", len(states)-1, "instructions through tick", t)
    for code in range(256) if args.all else [0x66, 0x69, 0x96, 0x99]:
        a = four("0", "1", "0", code, args.backend)
        b = four("0", "1", "1", code, args.backend)
        if a[:2] != b[:2]:
            raise AssertionError("branch-dependent clock")
        if not args.all:
            print(code, a, b)
    if args.all:
        print(f"{a[0]} verified every table on both branches of all 256 programs.")


if __name__ == "__main__":
    main()
