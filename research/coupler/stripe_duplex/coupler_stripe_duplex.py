"""Two independent address lanes and the first raw Rule 30 delivery."""

from research.coupler.stripe_halo.coupler_stripe_halo import ends
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(program, enclosed=True):
    """0 is empty. 1, 2 and 3 select the first lane, second lane or both."""
    if not isinstance(program, str) or set(program) - set("0123"):
        raise ValueError("invalid command")
    patch = list("1000111010" + "001010"*2*(len(program)+1))
    for j, cmd in enumerate(program):
        i = 28 + 12*j
        patch[i] = str(int(cmd) & 1)
        patch[i+1] = str(int(cmd) >> 1)
    extra, period = ("00101000101", "10") if enclosed else ("", "001010")
    return Row("".join(patch) + extra, start=1, left="10", right=period)


def compare(a, b, size=None):
    if min(a, b) < 0:
        raise ValueError("negative address")
    if size is None:
        size = max(a, b)+1
    if size <= max(a, b):
        raise ValueError("address out of range")
    bits = ["0"]*size
    bits[a] = "1"
    bits[b] = str(int(bits[b])+2)
    return "".join(bits)


def read(stream):
    """One bit per ordinary tick. Only the first high after initialization counts."""
    iterator = enumerate(stream)
    for t, bit in iterator:
        if t >= 6 and bit == "1":
            following = [next(iterator)[1] for _ in range(3)]
            return t, 1 if following[0] == "1" else 2 if following[2] == "1" else 3
    return None


def replay(program, enclosed=True, backend="auto", extra=0):
    row = install(program, enclosed)
    index = next((j for j, code in enumerate(program) if code != "0"), None)
    if extra < 0 or (enclosed and index is None):
        raise ValueError("use the open carrier for silence, with a nonnegative horizon")
    horizon = 20 + 6*len(program) + extra
    windows = [(s, 0, len(row.data)+s+5) for s in range(horizon+1)]
    engine, rows = sample(row, windows, backend)
    observation = read(cells[t+10] for t, cells in enumerate(rows))
    if index is None:
        if observation is not None:
            raise AssertionError(("false report", observation))
        return engine, None
    if observation != (12+6*index, int(program[index])):
        raise AssertionError(("delivery", observation, index))
    t, result = observation
    high = t+8
    delay = next((j for j in range(9) if rows[t+j][high-1:high+1] == "01"), None)
    if delay != 2+2*result:
        raise AssertionError(("wrong repair delay", result, delay))
    if (int(rows[t+4][high]) != int(result == 1)
            or int(rows[t+6][high]) != int(result != 3)):
        raise AssertionError("incorrect comparison")
    if enclosed:
        end = len(row.data)
        for offset, holds in ((0, True), (4, result != 1), (6, result == 3)):
            left, right = ends(rows[t+offset])
            if right != end+t+offset or (right-left == end-8+offset) != holds:
                raise AssertionError(("span", t, offset, left, right))
    return engine, (t, result, delay)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, nargs="?", default=12)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    n = args.address
    for a, b in ((n, n+1), (n+1, n), (n, n)):
        name, (t, value, shift) = replay(compare(a, b, n+2), True, args.backend)
        print(f"{name}  a={a}  b={b}  tick={t}  command={value}  delay={shift}")
    print("open carrier with empty lanes", replay("0"*(n+2), False, args.backend))
