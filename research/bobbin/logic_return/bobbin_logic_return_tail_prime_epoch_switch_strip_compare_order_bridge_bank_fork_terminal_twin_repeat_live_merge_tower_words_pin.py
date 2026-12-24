"""Independent finite contact tests for the two literal-source orientations.

The long odd case starts on the steady 0x2473 orbit. The even case tests a
finite silent guard on a different common suffix. Neither enumerates the much
larger higher-rank positions in the alternating controller proof.
"""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat as repeat
from research.general.rule30.rule30 import Row


H = repeat.H
D = repeat.D
F = repeat.FAR
PORT = repeat.PORT
LOCAL = f"{repeat.LOCAL:081b}"[::-1]


def reference(j, backend):
    """Each chosen patch has a silent guard through the time of contact."""
    if j == D:
        return 0, repeat.early.preparation(backend)[:j]
    if j <= H + 8:
        raise ValueError("need room after the controller")
    # With the short 10011 prefix the even guard goes low at the
    # tested phases. The actual guard values are checked independently.
    source = LOCAL + ("10011" if j % 2 == 0 else "")
    return H + 1 - len(LOCAL), source.ljust(j-H-1+len(LOCAL), "0")


def trial(origin, prefix, j, a, b, v, backend="auto"):
    """A single initial patch. Sample one unmodified Rule 30 orbit."""
    o = 1 - j % 2
    g = H - 1 - o
    t = (j-g)//2
    patch = prefix[:g-1-origin] + str(b ^ o) + str(a ^ o) + prefix[g+1-origin:]
    if len(patch) + origin != j:
        raise AssertionError("target position")
    row = Row(patch + str(v) + "1", origin)
    windows = [(3, H-3, 1), (32, PORT+2-32, 15)]
    windows += [(u, j-1-u, 3) for u in range(t+1)]
    windows += [(u, j-2-u, 7) for u in range(t, t+4)]
    name, bits = repeat.check(row, windows, backend)
    if bits[:2] != [str(a & b), repeat.RESTORED + str(a & b)]:
        raise AssertionError(("gate", j, a, b, v, bits[:2]))
    if any(w[0]+w[2] != "01" for w in bits[2:-5]) or bits[-5][0]+bits[-5][2] != str(a)+"1":
        raise AssertionError(("guard", j, a, b, v))
    return name, "".join(w[1] for w in bits[2:-4]), bits[-4:]


def replay(j, backend="auto"):
    origin, prefix = reference(j, backend)
    outcomes = {}
    bias = {}
    tables = {}
    for a, b, v in product(range(2), repeat=3):
        name, history, sample = trial(origin, prefix, j, a, b, v, backend)
        if (a, b, v) == (0, 0, 0):
            phase = history
        if history != (phase.translate(str.maketrans("01", "10")) if v else phase):
            raise AssertionError(("old data", j, a, b, v))
        left, guard, old = map(int, sample[0][:3])
        if bias.setdefault(a, left ^ b) != left ^ b or guard != a:
            raise AssertionError(("input", j, a, b, v))
        new = int(sample[1][2])
        if new != left ^ (guard | old):
            raise AssertionError(("write", j, a, b, v))
        if sample[1][3:5] != str(1-a) + str(1-old):
            raise AssertionError(("latch", j, a, b, v))
        out = int(sample[2][4])
        if out != new ^ (1-(a & old)):
            raise AssertionError(("readback", j, a, b, v))
        tables.setdefault((a, b), []).append(new)
        outcomes[a, b, v] = old, new, out
    if set(map(tuple, tables.values())) != set(product(range(2), repeat=2)):
        raise AssertionError(("unary programs", j, tables))
    return name, bias, outcomes


if __name__ == "__main__":
    for target in (D, F):
        print(target, replay(target), flush=True)
