"""An address stores a computed bit and supplies another Rule 30 write.

At each step the origin moves seven sites left. All memory and command
samples in this script come from one ordinary space-time cone.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path

from research.general.orbits import orbits
from research.quick_library.overview.quick_library import SHALLOW, commands, data, left_bits
from research.quick.lifetime.quick_lifetime_boxes import pack
from research.general.rule30.rule30 import Row, binary

STORE = (51, 0x3BBBBBAE33E53, 0x18810C)
READ = (
    (39, 0x3BBBA80000, 0x7FFFF),
    (39, 0x3BBABDCA00, 0x21FF),
)
HEAD = [1, 0, 1, 1, 1, 1, 1]
BEAT = [0, 2, 2, 2]


def step(value, operand):
    return 1-(value & operand)


def request(bits, count, value=0, suffix="", *, wait=None):
    """Build one finite cone with count active instructions.

    The prefix through the distant input is periodic during loading.
    After count steps the register is at the fixed origin. The high
    suffix has no role in compiling the left half.
    """
    bits = binary(bits)
    if not bits or count < 0:
        raise ValueError("expected a command word and a nonnegative step count")
    if wait is None:
        wait = count
    load = 41+8*wait
    if wait < 0 or load < 7*count:
        raise ValueError("wait too short to separate the program from the station")
    word = (bits*((count+len(bits)-1)//len(bits)))[:count]
    at = 7*count
    width = load+97*count+30
    # A continuation of zeros suffices through the displayed observations.
    west = "0"*width
    for b in reversed(word):
        rail = HEAD+list(map(int,west[:-7]))
        west = left_bits(commands(*STORE)+commands(*READ[int(b)]), rail)
    west = left_bits(BEAT*(10+2*wait)+[0], map(int,west))
    row = Row(west[::-1]+data(0, value, suffix), at-width+1)
    assert all(row[j] == int("0010011"[j%7]) for j in range(1,at+1))
    return row, word, load


def replay(bits, count, value=0, suffix="", *, wait=None, backend="auto", change=None):
    """Sample the real orbit, optionally changing one latch in a comparison."""
    row, word, load = request(bits, count, value, suffix, wait=wait)
    if change is not None and not 0 <= change < count:
        raise ValueError("comparison requires an active round")
    cells = [(load+90*j, 7*(count-j)+17, 1) for j in range(count+1)]
    cells.extend((load+90*j+12, 7*(count-j)+15, 1) for j in range(count))
    cells.extend((load+90*j+51, 7*(count-j)-10, 28) for j in range(count))
    flip = None if change is None else (load+90*change+12, 7*(count-change)+15)
    name, out = orbits.sample(row, sorted(cells), backend, flip=flip)
    history = [value]
    for j, (b, trace) in enumerate(zip(word, out[2::3])):
        latch = history[-1] ^ int(j == change)
        assert trace[0] == b
        assert int(trace[24]) == 1-latch
        assert int(trace[20 if latch else 27]) == 0
        history.append(step(latch, int(b)))
    assert out[::3] == list(map(str, history))
    assert out[1::3] == list(map(str, history[:-1]))
    return name, load, history


def _slot(mode, value):
    if mode:
        return 27, [0x5f | (x << 7) for x in SHALLOW[value]]
    return 20, list(SHALLOW[value])


@lru_cache(maxsize=32)
def terminal_left(n):
    """Compile an alternating tail and one common patch for the two outcomes."""
    if n < 0:
        raise ValueError("need a nonnegative full instruction count")
    depth = 361+547*n+475
    west = "1"*361 + "10"*((depth+1)//2)
    west = west[:depth+2]
    store = commands(*STORE)
    read = commands(*READ[1])
    for i in range(n+1):
        begin = 12 if i == n else 0
        west = left_bits(store[begin:]+read, HEAD + list(map(int, west[:-7])))
    assert west[-2:] == "10"
    return west[:-2][::-1]


def monitor_seed(n, value, suffix=""):
    """One data bit at 7*n+22. Both tails are fixed for all n."""
    if value not in (0, 1):
        raise ValueError("need a data bit")
    west = terminal_left(n)
    x = 0x2facfa | (value << 14)
    word = f"{x:027b}"[::-1] + binary(suffix) + "1"
    return Row(west+word, 7*(n+1)+1-len(west), "10", "0")


def marker(value):
    head = _slot(1, value)[1][0] % (1 << 17)
    return "1"*361 + f"{head:017b}"[::-1]


def monitor(n, value, suffix="", *, extra=120, backend="auto"):
    """Replay both stationary detectors including ticks after the expected hit."""
    if extra < 0:
        raise ValueError("invalid extension")
    row = monitor_seed(n, value, suffix)
    t = 78+90*n
    name, out = orbits.sample(row, [(j, -360, 378) for j in range(t+extra+1)], backend)
    marks = [marker(0), marker(1)]
    hits = [(j, marks.index(s)) for j, s in enumerate(out) if s in marks]
    assert hits == [(t, value ^ ((n+1) % 2))]
    return name, hits[0]


def _bank(width, values):
    return f"⟨{width},{len(values)},{pack(width, values)}⟩"


def _check(name, cmd, tag, source, dest, wait):
    """Check both incoming bits and all the edges in one pulse transport."""
    text = (REPO_ROOT / "Rule30" / f"QuickLibrary{name}.lean").read_text()
    n, c, q = cmd
    assert f"pulse {hex(c)} {hex(q)}" in text and f"Wire.of {n} " in text
    label = ", ".join(("false", "true")[a] for a in tag)
    width, states = source
    for t in range(n):
        assert f"| {label}, {t} => {_bank(width, states)}" in text
        bit = c >> t & 1
        assert all(x % 32 != 16 and (bit or x & 1 == q >> t & 1) for x in states)
        new_width = width - int(dest is not None and t >= wait and width > dest[0])
        out = []
        for state, high in product(states, range(2)):
            x = state | (high << width)
            out.append(((2*x+bit) ^ (x | (x >> 1))) % (1 << new_width))
        states = sorted(set(out))
        if dest is not None and t+1 == n:
            assert dest[0] == new_width and set(states) <= set(dest[1])
            states = dest[1]
        indices = {x: j for j, x in enumerate(states)}
        assert len(indices) <= 128
        edges = pack(7, (indices[x] for x in out))
        assert f"| {label}, {t} => {edges}\n" in text
        width = new_width
    assert f"| {label}, {n} => {_bank(width, states)}" in text
    return width, states


def validate():
    """Independently replay the latch, address and write certificates."""
    _, c, q = STORE
    for v in (0, 1):
        first = (12, c % 4096, q % 4096)
        width, words = _check("Latch", first, (v,), _slot(1, v), None, 0)
        assert width == 27 and all((x >> 14) & 1 == v for x in words)
        for k in (0, 1):
            changed = width, [x ^ ((v ^ k) << 14) for x in words]
            _check("Address", (39, c >> 12, q >> 12), (v, k), changed, _slot(1-k, 0), 8)
    for b, m in product((0, 1), repeat=2):
        _check("Write", READ[b], (b, m), _slot(m, 0), _slot(0, m | (1-b)), 20*b)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1101")
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--value", type=int, default=0)
    parser.add_argument("--suffix", default="10101")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--alarm", action="store_true", help="use the finite terminal rail")
    parser.add_argument("--change", type=int, help="flip the latch in this zero-based round")
    args = parser.parse_args()
    validate()
    if args.alarm:
        if args.change is not None:
            parser.error("--change is for the repeated program")
        name, (t, bit) = monitor(args.steps, args.value, args.suffix, backend=args.backend)
        print(f"Site {7*args.steps+22} set to {args.value}. "
              f"Detector {bit} fired at tick {t} using {name}.")
        return
    name, load, history = replay(args.bits, args.steps, args.value, args.suffix,
                                 backend=args.backend, change=args.change)
    print("tick  site  value")
    for j, v in enumerate(history):
        print(f"{load+90*j:4}  {7*(args.steps-j)+17:4}  {v:5}")
    if args.change is not None:
        print(f"Comparison with one latch changed in round {args.change}.")
    print(f"All {args.steps} address writes and returns verified using {name}.")


if __name__ == "__main__":
    main()
