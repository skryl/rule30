"""Run a signed phase register, its tap readout, and a countdown exit."""
import argparse
from functools import lru_cache
import subprocess

from research.general.branches.branch import INVERSE_EXE, restore
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.general.ruler.ruler import PERIOD, taps
from research.general.weighted.weighted import OPS, TRIT, signs
from research.general.counted.wire import B
from research.general.zero.zero_test import GUARD, H, drive, wire

RUN = "000010001110000111000111111"
STOP = "000010000100100101110010011"
DELAYS = (8, 6, 8, 7, 15, 9, 11, 10, 14, 12, 14, 12, 14, 13, 23, 15, 17, 16, 20, 18)


def interval(depth):
    q, r = divmod(depth, 20)
    return 12*q + DELAYS[r] + 4*(q == 1 and r in (4, 14))


def padding(width):
    return (B*((width+19)//20))[-width:] if width else ""


@lru_cache(maxsize=256)
def digits(n):
    return tuple(taps(n, RUN))


def bits(x, width):
    return f"{x:0{width}b}"[::-1][:width]


@lru_cache(maxsize=256)
def forward(z, width):
    """Return sites [-width,0) of the canonical nonnegative phase z."""
    if z < 0 or width < 0:
        raise ValueError("need nonnegative phase and width")
    if not width:
        return ""
    x = packed(padding(width)+RUN)
    mask = (1 << (width+len(RUN)))-1
    border = packed(GUARD) << (width+len(RUN))
    for _ in range(32*z):
        x = evolve(x | border, 12) & mask
    return bits(x, width)


@lru_cache(maxsize=16)
def past(n, width, backend):
    """Undo n clock cycles. The clock in this encoding starts at tick 36."""
    border = drive()[36:]+drive()[:36]
    target = padding(width)
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(PERIOD*n, target, border)
    text = f"{PERIOD*n}\n{''.join(map(str, border))}\n{target}\n"
    result = subprocess.run([INVERSE_EXE, backend], input=text, capture_output=True,
                            text=True, check=True)
    used, data = result.stdout.splitlines()
    if len(data) != width or backend not in ("auto", used):
        raise AssertionError("invalid inverse scan")
    return data


def full_phase(z, backend="auto"):
    """Return a patch left of zero, of length divisible by twenty.

    For negative phases we try a short inverse first, then check the
    *entire* light cone where a difference could survive. A failure
    selects the proved bound of 8448 cells per cycle.
    """
    if z >= 0:
        return forward(z, 640*z)
    n, tick = -z, -PERIOD*z
    for width in (1920*n, 20*((8448*n+19)//20)):
        left = past(n, width, backend)
        size = width+2*tick
        row = Row(left+RUN, -width, B[::-1], B)
        _, (output,) = sample(row, [(tick, tick-size, size)], backend)
        if output == padding(size):
            return left
    raise AssertionError("the full inverse failed the clock check")


def compact_phase(z, precision):
    """The left strip for the low bits uses only forward evolution."""
    if precision < 1:
        raise ValueError("precision must be positive")
    d = digits(precision+1)[-1]
    width = 20*((d+19)//20)
    return B[:width-d]+forward(z % (1 << precision), d)


def prepared(commands, state):
    """Use the first 36 ticks of the countdown on the nonnegative side."""
    word = H+GUARD+wire(commands)+TRIT.states[state]
    return bits(evolve(packed(word), 36), len(word))


def base(commands):
    return 18*len(commands)+1


def encode(m, commands, precision=None, backend="auto"):
    """Offsets, widths and repetitions use the input length and m alone."""
    if set(commands)-set(OPS):
        raise ValueError("expected long weighted commands")
    z = m-base(commands)
    left = (compact_phase(z, precision) if precision is not None
            else full_phase(z, backend))
    right = prepared(commands*32+"B"+" "*14, 1)
    return Row(left+right, -len(left), B[::-1], "0")


def scan(strip, precision):
    """Recover the signed value from exactly one tap per bit."""
    d = 0
    for i, depth in enumerate(digits(precision)):
        if strip[-depth-1] != forward(d, depth+1)[0]:
            d |= 1 << i
    return d if 2*d < (1 << precision) else d-(1 << precision)


def trajectory(word, m=0, full=False, backend="auto"):
    """Sample all releases, including the physical exit, on one trajectory."""
    commands = signs(word)
    precision = max(1, (2*(abs(m)+len(word))).bit_length())
    row = encode(m, commands, None if full else precision, backend)
    sites = digits(precision)
    width = sites[-1]+1
    limit = base(commands)+len(word)
    windows = []
    for k in range(limit+1):
        t = PERIOD*k
        windows.append((t, t-width, width+27))
        for d in sites:
            s = t+interval(d)
            windows.append((s, s-1-d, 1))
    windows.sort()
    used, data = sample(row, windows, backend)
    seen = dict(zip(windows, data))
    for k in range(limit+1):
        t = PERIOD*k
        raw = seen[t, t-width, width+27]
        register, header = raw[:width], raw[width:]
        if header not in (RUN, STOP):
            raise AssertionError("unexpected countdown header")
        value = scan(register, precision)
        go = int(header == RUN)
        probes = []
        for i, d in enumerate(sites):
            s = t+interval(d)
            bit = int(seen[s, s-1-d, 1])
            probes.append(bit)
            if value % (1 << i) == 0:
                assert bit == (go ^ ((value >> i) & 1))
        zero = all(p == go for p in probes)
        assert zero == (value == 0)
        yield dict(tick=t, slot=k, active=go, register=register, value=value,
                   probes="".join(map(str, probes)), zero=zero, backend=used)
        if not go:
            return
    raise AssertionError("no exit at or before the length bound")


def branch(m, commands, future, backend="auto"):
    """Load a continuation to receive the zero or positive trit at a fixed time."""
    n = len(commands)
    distance = 14*abs(m)+276*n+16
    row = encode(m, commands, None, backend)
    prefix = wire(future)+B*(32*distance+row.start//20)
    return (Row(prefix+row.data, row.start-len(prefix), B[::-1], "0"),
            PERIOD*(base(commands)+distance-m), -640*distance)


def receive(word, future="BP", m=0, backend="auto"):
    """The branch contract requires a nonnegative final sum."""
    row, tick, edge = branch(m, signs(word), future, backend)
    windows = [(tick, tick+edge, 16)]
    windows += sorted((t, t+edge-326*i, 16) for i in range(1, len(future)+1)
                      for t in range(tick+204*i, tick+228*i+1, 12))
    _, raw = sample(row, windows, backend)
    seen = dict(zip(windows, raw))
    q = TRIT.states.index(seen[windows[0]])
    assert q in (0, 1)
    yield tick, tick+edge, q
    for i, c in enumerate(future, 1):
        _, action, delta = OPS[c]
        tick += 216+12*delta[q]
        site = tick+edge-326*i
        q = action[q]
        assert seen[tick, site, 16] == TRIT.states[q]
        yield tick, site, q


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="a word over +, - and .")
    parser.add_argument("--start", type=int, default=0)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--full", action="store_true")
    modes.add_argument("--continue-with", metavar="COMMANDS")
    parser.add_argument("--all", action="store_true", help="show every launch")
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "python", "scalar", "avx2", "avx512"])
    args = parser.parse_args()
    if set(args.word)-set("+-."):
        parser.error("invalid sign word")
    if args.continue_with is not None:
        if set(args.continue_with)-set(OPS):
            parser.error("expected long continuation commands")
        if args.start+args.word.count("+") < args.word.count("-"):
            parser.error("the continuation requires a nonnegative sum")
        print("    tick      site  trit")
        for t, a, q in receive(args.word, args.continue_with, args.start, args.backend):
            print(f"{t:8d}  {a:8d}  {q:4d}")
    else:
        print("    tick  run  signed  probes  zero")
        for r in trajectory(args.word, args.start, args.full, args.backend):
            if args.all or not r["active"]:
                print(f"{r['tick']:8d}    {r['active']}  {r['value']:6d}"
                      f"  {r['probes']:>6}  {str(r['zero']):>5}")
