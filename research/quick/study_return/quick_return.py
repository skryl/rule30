"""Two programmable output bits on the stationary eight-tick clock."""
from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import subprocess

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# Entry g+16*h is the first 23-bit program found for g, h in numeric order.
PROGRAMS = (
    0x4ef5d0, 0x7a4837, 0x112be2, 0x1cb290, 0x45899f, 0x3a0809, 0x008a9f, 0x013078,
    0x2295af, 0x073c27, 0x008d90, 0x1d2eaf, 0x091380, 0x076ce6, 0x021975, 0x0013d4,
    0x4abb0a, 0x77f891, 0x03b617, 0x3d8694, 0x1fa73a, 0x1cc4e0, 0x090840, 0x01e168,
    0x12a5b2, 0x0fb14f, 0x01283c, 0x03f58c, 0x047fc5, 0x01234a, 0x00e507, 0x00ebfd,
    0x00fdb3, 0x0fbac9, 0x07d198, 0x023eb8, 0x070700, 0x075e5f, 0x03cdfd, 0x00fc4a,
    0x01d3ff, 0x03a81b, 0x09f4af, 0x007dab, 0x013283, 0x011e22, 0x00f084, 0x00e49f,
    0x08ec3e, 0x088e5d, 0x048532, 0x0ea0de, 0x03d77b, 0x0275c0, 0x0070b2, 0x001efa,
    0x011be7, 0x027f20, 0x11a29c, 0x04dae4, 0x00e163, 0x008b6d, 0x0039e2, 0x00465a,
    0x4cbedb, 0x0e2fe7, 0x09f839, 0x08b973, 0x0982c6, 0x021120, 0x126d50, 0x026c25,
    0x13be6e, 0x01f2d6, 0x03f6f9, 0x012f56, 0x03ce9e, 0x0835c9, 0x007827, 0x01ff75,
    0x074873, 0x075547, 0x026cf3, 0x04a376, 0x1db852, 0x093f2a, 0x021157, 0x0965b9,
    0x025bab, 0x007768, 0x0436ec, 0x00e88c, 0x009447, 0x01f9fb, 0x021353, 0x01c398,
    0x0900f2, 0x01c947, 0x0089ab, 0x0039be, 0x111ff9, 0x04d725, 0x01cfbc, 0x002403,
    0x008e0b, 0x00f743, 0x02161b, 0x013d0c, 0x000f67, 0x000f1d, 0x000fd8, 0x0071a8,
    0x0090a0, 0x04e128, 0x076302, 0x0214c6, 0x007d67, 0x01dbc6, 0x001075, 0x010948,
    0x003927, 0x01c777, 0x0269a9, 0x010f6d, 0x000fff, 0x0084a1, 0x007aa3, 0x0098e3,
    0x4aea9e, 0x01eda7, 0x07bfb0, 0x0267ae, 0x0ead62, 0x023089, 0x00e4b4, 0x009e96,
    0x089cab, 0x04ffa6, 0x0381db, 0x020896, 0x000977, 0x007dac, 0x00f657, 0x00498f,
    0x038faf, 0x0f365d, 0x0464f8, 0x03801c, 0x0e8021, 0x004726, 0x004d54, 0x00975f,
    0x09d311, 0x123908, 0x0f266e, 0x008b8b, 0x09c251, 0x000821, 0x0011e8, 0x001ec2,
    0x0847b3, 0x0f8af9, 0x03c59e, 0x039c4f, 0x04e7b1, 0x004741, 0x047ecc, 0x00eb56,
    0x020625, 0x0275df, 0x0e3f02, 0x01f023, 0x007830, 0x00f447, 0x01eeff, 0x001fbf,
    0x03e969, 0x08ab04, 0x07391f, 0x0023ca, 0x004626, 0x00809f, 0x0012c2, 0x0020b9,
    0x0075ab, 0x012f52, 0x0268d4, 0x0043b6, 0x0041bc, 0x00e527, 0x000fce, 0x007e47,
    0x13f756, 0x0083cd, 0x07ee77, 0x002296, 0x010720, 0x00e359, 0x00812e, 0x009338,
    0x1ff1de, 0x010192, 0x0492f1, 0x002307, 0x09bd48, 0x02658c, 0x013f87, 0x00e7f4,
    0x072327, 0x001f2a, 0x010037, 0x0007ce, 0x00884a, 0x0095a6, 0x0071f1, 0x025279,
    0x04608d, 0x003bd6, 0x00ecbd, 0x012e13, 0x043411, 0x00e6a1, 0x007091, 0x00827c,
    0x00f75b, 0x04f23e, 0x0045ae, 0x001f94, 0x03a5cd, 0x004a18, 0x04c515, 0x001f16,
    0x03a202, 0x03d7f9, 0x00ed1c, 0x003f5a, 0x0092cd, 0x007030, 0x046231, 0x007847,
    0x0022b0, 0x00980a, 0x001019, 0x001292, 0x010217, 0x009435, 0x008242, 0x00250a,
    0x022beb, 0x000411, 0x01edf9, 0x000f0f, 0x0043a4, 0x007f61, 0x001277, 0x009a82,
)


def seed(g, h, a, b):
    if g not in range(16) or h not in range(16) or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two opcodes in 0..15 and two input bits")
    word = 0x97D | (a << 1) | (b << 7) | (PROGRAMS[g+16*h] << 25)
    return Row("01111101"+f"{word:048b}"[::-1], -7, "1011111")


def marker(cells):
    """From site −6 through 5, including the phase check."""
    return cells[:10] == "1010101110" and cells[10:12] != "00"


@dataclass(frozen=True)
class Transfer:
    tick: int
    data: int
    stored: int


def replay(g, h, a, b, *, replace=None, backend="auto"):
    """The ordinary run has replace=None. A diagnostic supplies v at cell 2."""
    row = seed(g, h, a, b)
    if replace not in (None, 0, 1):
        raise ValueError("replacement must be a bit")
    v = b if replace is None else replace
    first = 12 if a and not b else 20
    flip = (first+4, 2) if v != b else None
    name, cells = sample(row, [(t, -6, 12) for t in range(325)], backend, flip=flip)
    times = [t for t, c in enumerate(cells[:317]) if marker(c)][:13]
    assert len(times) == 13 and times[0] == first and 172 <= times[12] <= 316
    assert cells[4][7:9] == str(a)*2
    records = []
    for t in times:
        data = cells[t][10]
        # The native replay samples before making a diagnostic edit.
        assert cells[t+4][8] == data
        stored = str(v) if t == first else data
        assert cells[t+6][5:8] == "111"
        assert cells[t+7][6:9] == "00"+stored
        assert cells[t+8][7:9] == stored*2
        records.append(Transfer(t, int(data), int(stored)))
    bits = [r.data for r in records]
    assert bits[:2] == [b, 1-(a & v)]
    assert bits[-2:] == [(f >> (a+2*v)) & 1 for f in (g, h)]
    return name, records


def search(backend="auto", stop=1 << 23, start=0):
    """Regenerate the table on an interval using the native word runner."""
    exe = REPO_ROOT.joinpath("transfer_search")
    result = subprocess.run([exe, backend, str(stop), str(start)],
                            capture_output=True, text=True, check=True)
    items = (map(int, line.split()) for line in result.stdout.splitlines())
    return result.stderr.strip(), {(g, h): code for g, h, code in items}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", type=int, nargs="?", default=6, help="first output, XOR by default")
    parser.add_argument("h", type=int, nargs="?", default=8, help="second output, AND by default")
    parser.add_argument("a", type=int, nargs="?", default=1)
    parser.add_argument("b", type=int, nargs="?", default=1)
    parser.add_argument("--replace", type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto", choices=("auto", "avx512", "avx2", "scalar"))
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.search:
        message, table = search(args.backend)
        assert tuple(table[k % 16, k // 16] for k in range(256)) == PROGRAMS
        print(message, "and matched all 256 stored programs")
    if args.check:
        for g, h, a, b, v in product(range(16), range(16), range(2), range(2), range(2)):
            name, _ = replay(g, h, a, b, replace=v, backend=args.backend)
        print(name, "matched 1,024 ordinary orbits and 1,024 single-cell comparisons")
    if not (args.check or args.search):
        name, rows = replay(args.g, args.h, args.a, args.b, replace=args.replace, backend=args.backend)
        print(name, f"program {PROGRAMS[args.g+16*args.h]:06x}")
        print("transfer  tick  data  stored  role")
        for n, r in enumerate(rows, 1):
            role = {1: "B", 2: "NAND", 12: "G", 13: "H"}.get(n, "")
            print(f"{n:8}  {r.tick:4}  {r.data:4}  {r.stored:6}  {role}")


if __name__ == "__main__":
    main()
