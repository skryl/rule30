"""A fixed 75-cell moving detector for Dial Tri's eight cyclic tag inputs."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.queue_dial.train.queue_dial_train import phase
from research.queue_dial.tri.queue_dial_tri import MASKS, source
from research.general.rule30.rule30 import Row
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

SEED = 0x6BE71EC8A77517641E
PERIOD = 1 << 26
PINS = (17, 23, 34)
IGNORE = sum(1 << bit for bit in PINS)
CARE = (1 << 75)-1-IGNORE
UPPER = (0x35F6F5EE5D0C7F1, 0x35F6F5EE5D3A6C3, 0x35F6F5EE5D0C78D, 0x35F6F5EE5D3A6BD)
MIDDLE = (0xCEE, 0xAE3, 0x1806, 0x1851, 0x1966, 0x124A, 0x1995, 0x796)
LOWER = ((0, 2), (5, 7), (5, 7), (8, 10), (8, 11), (13, 15), (4, 7), (8, 10))
GUARD = {
    ((UPPER[i % 4] << 17 | MIDDLE[i] << 4 | q) & CARE): m
    for i, m in enumerate(MASKS) for q in LOWER[i]
}


def tape(mask):
    if mask not in MASKS:
        raise ValueError("expected three bits")
    a, b, c = map(int, mask)
    return f"{1-c}{c}1{b}{1-b}1{1-a}{a}"


def encode(mask):
    """Use only the initial age and the same four-cell reset on every input."""
    start = 112*(age(0, tape(mask))-733)
    return walk(SEED, start) << 4 | 8


def votes(z):
    return "".join(str((z >> bit & 1) ^ int(j != 2)) for j, bit in enumerate(PINS))


def alarm(z):
    if z & CARE not in GUARD:
        return False
    a, b, c = (z >> i & 1 for i in PINS)
    return c >= a+b


def replay(mask, backend="auto", ticks=256):
    """Compare the moving update with full-row samples from the actual initialization."""
    if ticks < 1:
        raise ValueError("positive tick count required")
    z = encode(mask)
    row = Row(f"{z:075b}"[::-1], 1, phase(0))
    name, readings = sample(row, [(t, t+1, 75) for t in range(ticks)], backend)
    for t, sample_word in enumerate(readings):
        if int(sample_word[::-1], 2) != z:
            raise AssertionError(("ray", mask, t))
        z ^= z >> 1 | z >> 2
    return name


def scan(mask):
    """Check one complete period of the full 75-cell word."""
    initial = z = encode(mask)
    records = []
    for t in range(2*PERIOD):
        if z & CARE in GUARD:
            records.append((t, GUARD[z & CARE], votes(z), alarm(z)))
        z ^= z >> 1 | z >> 2
    run = source(mask)
    date = 112*(age(8, run.generated)-age(0, run.tape))
    if z != initial or records != [(date+delta, mask, mask, run.halt is not None)
                                    for delta in (0, PERIOD)]:
        raise AssertionError((mask, records))
    return records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masks", nargs="*", help="three-bit masks, defaults to all eight")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="step 2^27 ticks per input")
    args = parser.parse_args()
    for mask in args.masks or MASKS:
        print(mask, hex(encode(mask)), replay(mask, args.backend), flush=True)
        if args.full:
            print(scan(mask), flush=True)
