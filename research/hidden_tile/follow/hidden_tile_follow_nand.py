"""Periodic operand plates of the self-timed NAND register."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_rotor_gate import install as trigger
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, pair, tick


PLATES = (
    0xa64136a7ac4977ca874455217e8b2873586de3247ba7d26825b514d79889778d277e4fce264d8bc0e64ff425e4631a098611987d5b181da5a68254120c87cc55bd3ac40c165baf47811da4f3c25ca9ba6b30ac877063b2aedd181181c51b49995f661b512308414dfde0743116e710b2eed8495d134faafb3b7d03249e59cbada4046be0df8c297c3c440446c059648eeb41b98328e72a4ede399342198f2043f5ca0e700a19273d7642c472172c8a71042b687d04250835962bfda7ff7147ab086548307986df982c7645fe2c87a373cbdbcde199a71552fd7935762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106e5503e106274205d32cf2060ce190a52a689e7289f35fa99fe1e29a14d06c1,
    0xa64136a7ac4977ca874455217e8b2873586de3247ba7d26825b514d79889778d277e4fce264d8bc0e64ff425e4631a098611987d5b181da5a68254120c87cc55bf8bd11efd7cf1ca74c95466937bfe66b3034f79af13afc73eddcd6541da6435e6eeab7a4dd0de718144f0ee5364763f68abac6583da65c7664ec9cf61c5d2fce1c91f696e0b8fd817e87891930edc973b51728ef314990d3bc8c437135d86eb205fed3ffb8a5f82951e3afd80c1729641fd76a3b54d05a0263867985b30e7281066d273e76e456880cf260194fa5b8f4ffba8f3c98d229025bd35762c7e4bf81770d3a4ce08b4328e6a0f3c0cabc8593f746b0797f97fbe20d17a36e806e229fc89507619389f95def9500b7633029a1fd245649106e5503e106274205d32cf2060ce190a52a689e7289f35fa99fe1e29a14d06c1,
)


@cache
def layers(d):
    values = []
    v = PLATES[d]
    for i in range(34):
        if effective(v) != pair(i+16):
            raise AssertionError("mismatched output clock")
        values.append(v)
        v = tick(v | (pair(i) << 2472)) % (1 << 2472)
    if v != PLATES[d]:
        raise AssertionError("no idle return")
    return values


def install(f, g, a, operands, tail="1"):
    """One row. Input masks, initial bit and successive operand plates are independent."""
    if a not in (0, 1) or not binary(tail):
        raise ValueError("supply a binary initial bit and a nonempty binary tail")
    x = trigger(f, g)
    v = "0"+str(1-a)+binary(operands)

    def plate(d, n):
        return f"{layers(int(d))[(24+16*n) % 34]:02472b}"[::-1]

    data = "".join(plate(v[i], i) for i in reversed(range(len(v)))) + x.data[837:]
    west = "".join(plate(d, len(v)+i)[::-1] for i, d in enumerate(tail*17))
    return Row(data, 837-2472*len(v), west, x.right)


def replay(f, g, a, operands, *, tail="1", extra=0, flips=(), backend="auto"):
    if extra < 0:
        raise ValueError("negative extra samples")
    x = install(f, g, a, operands, tail)
    hits = [i for i, (b, c) in enumerate(zip(f, g)) if b == c == "1"]
    if not hits:
        raise ValueError("operands remain on the idle clock when there is no common 1")
    start = 9766+3060*hits[0]
    j = start-4107
    n = len(operands)+extra
    windows = []
    for i in range(n):
        windows.extend([(start+1854*i, j-618*i, 1),
                        (start+1854*i+905, j-618*i-305, 1)])
    windows.append((start+1854*n, j-618*n, 1))
    if any(i < 0 or i >= n for i in flips):
        raise ValueError("flip outside the requested instruction count")
    edits = [windows[2*i+1][:2] for i in flips]
    engine, rows = sample(x, windows, backend, flips=edits)
    return engine, "".join(rows[::2]), "".join(rows[1::2])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("f")
    p.add_argument("g")
    p.add_argument("start", type=int, choices=(0, 1))
    p.add_argument("operands")
    p.add_argument("--tail", default="1")
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--flip", type=int, action="append", default=[])
    args = p.parse_args()
    name, state, values = replay(args.f, args.g, args.start, args.operands,
                                 extra=args.extra, tail=args.tail, flips=args.flip)
    print(name, "diagnostic" if args.flip else "ordinary orbit")
    print("register", state)
    print("operands", values)
