"""Physical pulse encoding, repeated reloads, and visiting both outlets."""

from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_early as early
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin as twin
from research.general.orbits.orbits import rewind_moving, sample
from research.general.rule30.rule30 import Row


PORT = 58271
H = twin.MEMORY
D = twin.SHORT
FAR = twin.LONG
SPAN = 2736864
# At time 176768 of seed 0x2473 in increasing ray order, low bit first.
# Only 64 western cells are needed to calculate the first 32 port ticks.
LOCAL = 0x7A4D7DB443FCEE968E5A
RESTORED = f"{LOCAL:081b}"[::-1][66:-1]


@lru_cache(maxsize=3)
def pulse(cmd):
    bits = LOCAL ^ ({".": 0, "1": 1, "0": 2}[cmd] << 64)
    west, east = "", ""
    for _ in range(32):
        west += str((bits >> 64) & 1)
        east += str((bits >> 65) & 1)
        bits = (bits << 2) ^ ((bits << 1) | bits)
    return west, east


def source(code, slot=32):
    """Specify port pairs, with an optional periodic dwell after each pulse."""
    if not code or set(code) - set(".01") or slot < 32 or slot % 32:
        raise ValueError("expected a nonempty .01 program and a positive multiple of 32")
    return tuple(
        "".join(pulse(c)[j] + pulse(".")[j]*(slot//32-1) for c in code)
        for j in (0, 1)
    )


def inverse(west, east):
    """Bit-parallel inversion. The missing last row cannot affect these 2T sites."""
    a, b = int(west[::-1], 2), int(east[::-1], 2)
    digits = []
    for _ in range(2*len(west)):
        digits.append(str(b & 1))
        a, b = (b >> 1) ^ (a | b), a
    return "".join(reversed(digits))


def check(row, windows, backend):
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    name, values = sample(row, [windows[i] for i in order], backend)
    return name, [bits for i, bits in sorted(zip(order, values))]


def contact(code, q, backend="auto"):
    """Adjacent 32-tick pulses only, with no dwell for distant addresses."""
    west, east = source(code)
    z = inverse(west, east)
    row = Row(z + RESTORED + str(q), PORT+2-len(z))
    windows = [(t, PORT-t, 2) for t in range(len(west))]
    windows += [(t, PORT+2-t, 15) for t in range(32, len(west)+1, 32)]
    name, cells = check(row, windows, backend)
    if cells[:len(west)] != [a+b for a, b in zip(west, east)]:
        raise AssertionError(("source", code, q))
    readings = []
    for cmd, bits in zip(code, cells[len(west):]):
        q = q if cmd == "." else int(cmd)
        if bits != RESTORED+str(q):
            raise AssertionError(("restoration", code, q, bits))
        readings.append(q)
    return name, readings


def replay(code, q, d, slot=SPAN, backend="auto"):
    """Use one initial patch for all instructions, without changes during the run."""
    base = early.preparation(backend)
    if int(base[PORT-64:H+1][::-1], 2) != LOCAL:
        raise AssertionError("local reference")
    west, east = source(code, slot)
    z = rewind_moving(west, east, "0", 2*len(west)-1, backend)+east[0]
    row = Row(z + RESTORED + str(q) + base[H+1:D] + str(d), PORT+2-len(z))
    windows = []
    values = []
    for n, cmd in enumerate(code):
        q = q if cmd == "." else int(cmd)
        j = FAR if q else D
        a = n*slot
        b = a+slot
        # Check the complete control interval below H at release and return.
        windows += [(t, PORT+2-t, 15) for t in (a+32, b)]
        windows += [(t, H-t, j-H+1) for t in (b-16, b)]
        windows += [(t, D-t, 1) for t in (b-15, b-14)]
        values.append((q, j))
    name, samples = check(row, windows, backend)
    outcomes = []
    for n, (q, j) in enumerate(values):
        first, second, old, new, u, v = samples[6*n:6*(n+1)]
        if first != RESTORED+str(q) or first != second:
            raise AssertionError(("restoration", n, first, second))
        if old[:-1] != new[:-1] or old[-1] == new[-1]:
            raise AssertionError(("address", n, j))
        end = int(new[D-H])
        if q and end:
            raise AssertionError(("clear", n))
        if code[n] == "." and (n == 0 or not values[n-1][0]):
            if (int(u), int(v), end) != ((1-q) & (1-d), (1-q) & d, (1-q) & d):
                raise AssertionError(("interaction", n, q, d, u, v, end))
        outcomes.append((q, j, int(u), int(v), end))
        d = end
    return name, outcomes


if __name__ == "__main__":
    for word in product(".01", repeat=3):
        for data in range(2):
            contact("".join(word), data)
    print("54 three-pulse contact tests passed", flush=True)
    # Earlier physical windows. Supply slot=SPAN for the longer formal bound.
    print(0, 0, replay(".1.0.", 0, 0, 360000), flush=True)
