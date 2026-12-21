"""A terminal marker and an arbitrarily high count digit control a raw write."""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.general.grid_revisit.grid_revisit_majority_higher import Panel, payload
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup import weighted
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WAVE = "220201222120001212020122000212201212121220000212"
PILOT = WAVE*2 + WAVE[:8]
CLOCK = WAVE[8:] + WAVE[:8]
HEADER = f"{0x13F3:013b}"[::-1]


def memory(periods, width):
    """Direct bit-parallel action of the aligned clock on blank rays."""
    mask = (1 << width)-1
    x = 0
    for _ in range(periods):
        x = feed(x, CLOCK) & mask
    return x


@lru_cache(maxsize=32)
def index(k):
    """First changed memory ray after 2**k periods."""
    if not isinstance(k, int) or k < 0:
        raise ValueError("expected a nonnegative digit")
    width = 4*k+8
    while True:
        x = memory(1 << k, width)
        if x:
            return (x & -x).bit_length()-1
        width *= 2


def correction(k, total):
    j = index(k)
    return (memory((total%4) << k, j+2) >> (j+1)) & 1


@lru_cache(maxsize=8)
def install(k, weights):
    """Weights refer to all pins except the marker and independent end site."""
    j = index(k)
    receiver = HEADER + unscan(PILOT, "0"*(j+2))
    code = Panel(int(receiver[::-1], 2), len(receiver), ())
    return weighted.launch((1,) + tuple(w << (k+2) for w in weights), payload(code, 0))


def board(k, weights, value, bit, data):
    if bit not in (0, 1) or data not in (0, 1):
        raise ValueError("expected two bits")
    x = install(k, tuple(weights)).row((value << 1) | bit)
    return Row(str(int(data))+x.data[1:], x.start)


def geometry(k, weights, value):
    launch = install(k, tuple(weights))
    n = launch.cut + digit.WIDTH[0]
    total = sum(w*((value >> r) & 1) for r, w in enumerate(weights))
    t = launch.ticks + digit.DELAY[0] + 48*(total << k) + 104
    j = index(k)
    first = n+12
    high = n+13+j
    u, v = t+j//2+1, t+(j+1)//2+1
    return [(t, t-first, 1), (t, t-high, 1), (t, t-high-1, 1),
            (u, u-high, 1), (v, v-high-1, 1)]


def observe(k, weights, value, bit, data, *, edit=None, backend="auto"):
    """Sample the live marker, high digit, neighbor, sum and nonlinear write."""
    weights = tuple(weights)
    x = board(k, weights, value, bit, data)
    windows = geometry(k, weights, value)
    if edit not in (None, 0, 1, 2):
        raise ValueError("edit 0, 1 or 2 at contact")
    flip = windows[edit][:2] if edit is not None else None
    used, values = sample(x, windows, backend, flip=flip)
    return used, tuple(map(int, values))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=2)
    parser.add_argument("--weights", type=int, nargs="+", default=(1,))
    parser.add_argument("--value", type=int, default=1)
    parser.add_argument("--bit", choices=(0, 1), type=int, default=1)
    parser.add_argument("--data", choices=(0, 1), type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    k, w, value = args.k, tuple(args.weights), args.value
    inputs = k, w, value, args.bit, args.data
    x = board(*inputs)
    print("first changed ray", index(k), "pins", install(k, w).pins, "data site", x.start)
    print("run      marker  digit  neighbor  sum  write")
    for label, edit in (("original", None), ("marker", 0), ("digit", 1), ("neighbor", 2)):
        used, values = observe(*inputs, edit=edit, backend=args.backend)
        print(f"{label:8}", "     ".join(map(str, values)), used)


if __name__ == "__main__":
    main()
