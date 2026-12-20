"""A recurring four-cell patch drives fresh digits in the blank western region."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SEED = Row("1001", -3)


@dataclass(frozen=True)
class Register:
    engine: str
    rays: tuple[int, ...]
    launches: tuple[str, ...]

    def word(self, k):
        return tuple(int(self.launches[k][j-self.rays[-1]]) for j in self.rays)

    def load(self, k, bit, west=""):
        """Keep exactly the lower code to the east, replacing target and western cells."""
        if bit not in (0, 1) or set(west) - {"0", "1"}:
            raise ValueError("the western row must be binary")
        return Row(west + str(int(bit)) + self.launches[k][1:], self.rays[-1]-len(west))


def discover(bits, backend="auto"):
    """Find the rightmost differences from the patch at dyadic return dates."""
    if bits < 1:
        raise ValueError("positive bit count required")
    times = [4 << i for i in range(bits)]
    windows = [(t, -3-t, 2*t+4) for t in times]
    _, observations = sample(SEED, windows, backend)
    rays = []
    for cells in observations:
        if cells[-4:] != SEED.data:
            raise AssertionError("the seed patch was not restored")
        rays.append(cells[:-4].rindex("1") + 1 - len(cells))
    return tuple(rays)


def replay(bits=8, backend="auto"):
    """Sample one full cycle of the requested digits on a single ordinary orbit."""
    rays = discover(bits, backend)
    windows = [(4*k, 4*k+rays[-1], 1-rays[-1]) for k in range(2**bits+1)]
    engine, cells = sample(SEED, windows, backend)
    reg = Register(engine, rays, tuple(cells))
    if any(a <= b for a, b in zip(rays, rays[1:])):
        raise AssertionError("taps failed to move strictly west")
    if any(w[-4:] != SEED.data for w in cells) or cells[0] != cells[-1]:
        raise AssertionError("bad return")
    values = tuple(reg.word(k) for k in range(len(cells)))
    if len(set(values)) != 2**bits:
        raise AssertionError("a register word is missing")
    for i in range(bits):
        controls = {}
        for k, word in enumerate(values[:-1]):
            if word[i] == values[(k+2**i) % 2**bits][i]:
                raise AssertionError("missing digit flip")
            toggle = word[i] ^ values[k+1][i]
            if controls.setdefault(word[:i], toggle) != toggle:
                raise AssertionError("a higher bit changed the toggle")
        if sum(controls.values()) % 2 != 1:
            raise AssertionError("even truth table")
    if bits >= 3:
        for k, (low, mid, high, *_) in enumerate(values):
            if 4*high + 2*mid + low != -k % 8:
                raise AssertionError("bad modulo-eight counter")
    return reg


def trial(reg, k, bit, west="", backend="auto"):
    """Install a lower code, an arbitrary raw target and an arbitrary western row."""
    row = reg.load(k, bit, west)
    j = reg.rays[-1]
    _, (cell,) = sample(row, [(4, j+4, 1-j)], backend)
    toggle = reg.word(k)[-1] ^ reg.word(k+1)[-1]
    if int(cell[0]) != (bit ^ toggle) or cell[1:] != reg.launches[k+1][1:]:
        raise AssertionError("one-period target or code failed")
    return toggle


def drive(reg, i, n, backend="auto"):
    """The counterfactual clears only the two high cells of the restored patch."""
    j, p = reg.rays[i], 4 << i
    t = n*p
    windows = [(t, j+t, 1), (t+p, j+t+p, 1)]
    _, ordinary = sample(SEED, windows, backend)
    _, altered = sample(SEED, windows, backend, flips=[(t, t-3), (t, t)])
    if ordinary[0] == ordinary[1] or altered[0] != altered[1] or altered[0] != ordinary[0]:
        raise AssertionError("missing patch dependence")
    return int(ordinary[1]), int(altered[1])


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--bits", type=int, default=8)
    app = args.parse_args()
    result = replay(app.bits)
    print(f"{result.engine}, {len(result.launches)-1} distinct words, rays {result.rays}")
    for k in range(min(9, len(result.launches))):
        print(f"tick {4*k:3d}    {result.launches[k]}    {''.join(map(str, result.word(k)[::-1]))}")
    ordinary, altered = drive(result, app.bits-1, 1)
    print(f"highest digit next reads {ordinary}, clearing only the patch gives {altered}")
