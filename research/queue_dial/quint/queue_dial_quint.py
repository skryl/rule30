"""Five-stage visits on a fixed two-bit register. No wire assignments."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import seed
from research.penta.print.penta_print import PACKETS
from research.general.rule30.rule30 import Row


SCRIPT = "010000"
PHASE = ((2, 4), (1, 0))


def window(k):
    return 234*k+11, -108*k-1, 1


def addresses(size, parent):
    if size < 2 or size % 2 or parent < 0:
        raise ValueError("expected positive even size and nonnegative parent")
    return tuple((5*parent+2+i, 5*(size+3*parent+i)) for i in range(3))


@lru_cache(maxsize=3)
def medium(stages, backend="auto"):
    """Exact finite prefix of the common infinite western half-row."""
    n = len(SCRIPT)*stages
    return seed(SCRIPT*stages, n, backend)[:57*n]


def install(stages, a, b, backend="auto"):
    west = medium(stages, backend)
    packet = PACKETS[PHASE[int(a)][int(b)]]
    return Row(west+f"{packet:08b}"[::-1], -len(west))


def replay(size, parent, a, b, backend="auto"):
    """Read every stage and replay with zero, one or two physical toggles."""
    links = addresses(size, parent)
    n = links[-1][1]+1
    x = install(n, a, b, backend)
    pins = [window(j) for j in range(n)]
    mode, bits = sample(x, pins, backend)
    if bits != [str(int((a, b)[j % 2])) for j in range(n)]:
        raise AssertionError("incorrect unedited trace")
    sent = "".join(bits[j] for j, _ in links)
    if sent != "".join(bits[k] for _, k in links):
        raise AssertionError("affine delivery failed")
    result = []
    for flags in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)):
        contacts = [j for (j, _), f in zip(links, flags) if f]
        _, changed = sample(x, pins, mode, flips=[pins[j][:2] for j in contacts])
        # The native runner reports each row just before that row's edit.
        for k, bit in enumerate(changed):
            flip = sum(j < k and j % 2 == k % 2 for j in contacts) % 2
            if int(bit) != (int(bits[k]) ^ flip):
                raise AssertionError((flags, k, bit, bits[k]))
        result.append("".join(changed[k] for _, k in links))
    return mode, sent, *result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs="?", default=10)
    parser.add_argument("parent", type=int, nargs="?", default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("physical sender and receiver windows")
    for j, k in addresses(args.size, args.parent):
        print(window(j), window(k))
    print("a b mode sent flip0 flip1 flip2 flip01")
    for a, b in product(range(2), repeat=2):
        print(a, b, *replay(args.size, args.parent, a, b, args.backend))
