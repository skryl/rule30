"""Build seven-bit moving histories for the physical address switch."""

from argparse import ArgumentParser
from functools import lru_cache


def roll(w):
    return (w >> 1) | ((w & 1) << 6)


@lru_cache(maxsize=1)
def template():
    """Reverse the adjacent time histories ending at the first register."""
    out = [119]
    west, east = 0, 119
    while True:
        west, east = roll(east) ^ (west | east), west
        if (west, east) == (0, 119):
            break
        out.append(east)
        if len(out) > 980:
            raise AssertionError("template did not return")
    if len(out) != 980:
        raise AssertionError("unexpected period")
    return tuple(out[:1]+out[:0:-1])


def following(x, y):
    """A high in y forces a reset, fixing all seven phases of the next ray."""
    j = (y & -y).bit_length()-1
    out = 0
    for i in range(j, j+7):
        bit = ((x ^ (y | out)) >> (i % 7)) & 1
        out |= bit << ((i+1) % 7)
    if roll(out) != x ^ (y | out):
        raise AssertionError("bad temporal column")
    return out


def profile(q):
    result = [0, q]
    while result[-1]:
        result.append(following(*result[-2:]))
        if len(result) > 222:
            raise AssertionError("unexpected distance")
    return result


def pack(words):
    return sum(w << (7*i) for i, w in enumerate(words))


def lean():
    data = template()
    words = [data[(49-i) % 980] for i in range(980)]
    initial = sum((word & 1) << i for i, word in enumerate(words))
    print("import Rule30.CouplerStripeSwitchProfile")
    print()
    print("/-! Candidate periodic background and six finite strips. -/")
    print("namespace Rule30.WriteChain.Switch")
    print("set_option Elab.async false")
    print("set_option maxRecDepth 8192")
    print("set_option maxHeartbeats 4500000")
    print()
    print(f"def base : Nat := {initial:#x}")
    print(f"def table : Nat := {pack(words):#x}")
    for q in (119, 8, 60, 67, 124, 3):
        chain = profile(q)
        print()
        print(f"def strip{q} : Nat := {pack(chain):#x}")
        print(f"theorem valid{q} : Profile strip{q} {len(chain)-1} {q} {chain[-2]} := by")
        print("  decide +kernel")
    print()
    print("end Rule30.WriteChain.Switch")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    lean()
