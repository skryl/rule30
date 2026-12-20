"""Reproduce two persistent controls and their one-way transfer on Rule 30.

Forward samples use orbit_fast where available. A bit-parallel inverse sweep
measures the rear. Its equivalent forward observation has an exponential date.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_count import previous_mask
from research.bobbin.relay.bobbin_relay_rail_twin_joint import PULSE, trits
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


HEAD = 0x1123740C821
H = 46
BEFORE = "0202121212100"
FRONT = ("012120200", "021201212")
REAR = ("020212121210020202", "02021212121002122221212")
LEAD = ("012200212", "012201212")
END = "2221022102020002121212"


# Low bits are the earliest rays, in the same order as the Lean certificates.
FIRST = int(
    "C2A2E3FE53B4B11A6B696234DFD31469B68F767901EBA9BC18525C6A06FE98A34DFD31469AFE98A34DFD3146"
    "9AFE98CEFC7FAE1F2F76FB877F0B0D7684D6D2C03BC4F5767926C22E3C18517911A6FE96586407ADC4160149"
    "874224126204D4CA267CA4F503117C2A2E3FE53B4B11A6DA3DD9E407AEA6F0614971E0C2930EFE1525C6A06F"
    "E98CEFC7FAE1F2F76FB874224126204D7F4B19DF8FF5C3E501EADB3C80F5B679407ADC416014987422412620"
    "4D4CA267CA4F503117C2A2E3FE53B4B11A6DA3DD9E407AEA6F0614971A81BFA633BF1FEB87CBDDBEE1DFC2C3"
    "5DA135B4B00EF13D5D9E49B08B8F06145E4469BFA5961901EB7105805261D830A4C3B0615261D830A4C3B061"
    "5261D830A4C3B0615261D0890498813532899F293D40C45F0A8B8FF94ED2C469B68F767901EBA9BC18525C6A"
    "06FE98CEFC7FAE1F2F76FB877F0B0D7684D6D2C03BC4F5767926C22E3C18517911A6FE96586407ADC4160149"
    "874224126204D4CA267CA4F503117", 16)
TURN = int(
    "30B0D7684D6D2C03BC4F5767926C22E3C1854971E0C2930EFE161AED09ADA58A34D6D2C469BFA58A34DB47BB"
    "3C80F5B67949EAECF203D6D9E49B08B8F06145E4469BFA5961901EB7105805261D0890498813532899F293D4"
    "0C45F0A8B8FF94ED2C469B68F767901EBA9BC18517911A6FE9628D36D1EECF203D5B67926C22E3C18517911A"
    "6FE96586407ADC4160149874224126204D4CA267CA4F503117", 16)
SECOND = int(
    "18586BB426B69601DE27ABB3C9361171E0C2A4B8F06149877F0B0D7684D6D2C51A6B696234DFD319DF8FF5C3"
    "E501EADB3CA03D7537830A4B8D40DFD319DF8FF5C3E5EEDF70EFE161AED09ADA5807789EAECF24D845C7830A"
    "92E3BF8545C760C2A2E3FE53B4B11A6DA3DD9E49B08B8F06145E4469BFA5961901EB7105805261D089049881"
    "3532899F293D40C45F0A8B8FF94ED2C469B68F767901EAECF203D70F97BB7DC3BF8549877F0A8B8EC18586BB"
    "426B69601DE27ABB3C9361171E0C28BC88D37F4B2C3203D6E20B00A4C3A1120931026BFA6204D6D2C469AFE9"
    "6204D6D2C51A6BFA58CEFC7FAE1F2F76FB877F0B0D7684D6D2C03BC4F5767926C22E3C18517911A6FE965864"
    "07ADB3C80F5C3E501EADC41601498760C2A4B8D40DFD319DF8FF5C3E501EB87CA4F576797BB7DC3BF8586BB4"
    "26B69601DE27ABB3C9361171E0C28BC88D37F4B2C3203D6E20B00A4B8D40DFD31469AFE96586407ADB3CA03D"
    "7537830A4B8D40DFD319DF8FF5C3E5EEDF70EFE161AED09ADA5807789EAECF293D5D9E501EAECF24D845C760"
    "C292E3C185261D830A92E3FE53B4B11A6DA3DD9E407AEA6F0614971A81BFA633BF1FEB87CBDDBEE1DF", 16)


def _prepare(source: str, word: int, width: int) -> int:
    for digit in source:
        # A pair of padding cells supplies the specified incoming trit.
        start = (0, 3, 2)[int(digit)]
        word = previous_mask((word << 2) | start, width+2) >> 2
    return word


def program(k: int, j: int | None) -> tuple[int, int]:
    """Raw record bits and their width at tick 13. None ends before transfer."""
    if k < 0 or (j is not None and j < 0):
        raise ValueError("expected nonnegative repetition counts")
    word = sum(FIRST << (2932*i) for i in range(k))
    if j is None:
        return word, 2932*k
    word |= TURN << (2932*k)
    n = 2932*k + 1254
    word |= sum(SECOND << (n+3493*i) for i in range(j))
    return word, n+3493*j


@lru_cache(maxsize=16)
def _stock(k: int | None) -> tuple[int, int, str]:
    if k is None:
        word, n = FIRST, 2932
        repeat, width = FIRST, 2932
    else:
        word, n = program(k, 0)
        repeat, width = SECOND, 3493
    period = _prepare(PULSE[:13], repeat, width)
    return _prepare(BEFORE, word, n), H+n, f"{period:0{width}b}"[::-1]


def launch(a: int, b: int, k: int | None = None) -> Row:
    """Repeat the first record forever, or transfer once after k records."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    stock, n, period = _stock(k)
    head = HEAD ^ (a << 28) ^ (b << 11)
    return Row(f"{(stock << H) | head:0{n}b}", 1-n, period)


def _decode(trace: str, pulse: str, markers: tuple[str, ...]) -> tuple[int, int]:
    n = 0
    while trace.startswith(pulse, n):
        n += len(pulse)
    for i, marker in enumerate(markers):
        if trace.startswith(marker, n):
            return n // len(pulse), i
    raise ValueError("incomplete marker or incompatible trajectory")


@dataclass(frozen=True)
class Reading:
    front: int
    rear: int
    front_marker: int
    rear_marker: int | None


def measure(row: Row, k: int, j: int | None = None, backend="auto") -> tuple[str, Reading]:
    """Read both complete traces without access to the two input values.

    If j is omitted, read just before the transfer. Otherwise read after
    k first records, the transfer and j second records.
    """
    word, width = program(k, j)
    n = H + width
    f_max = 132*k + (0 if j is None else 57+160*j)
    r_max = 23*k + (0 if j is None else 10+30*j)
    windows = [(13, 14-n, n)]
    windows.extend((t, t+1-n, 2) for t in range(13, 13+15*f_max+9))
    engine, raw = sample(row, windows, backend)
    frame = int(raw[0], 2)
    if frame >> H != word:
        raise ValueError("stock at tick 13 differs from the requested program")
    forward = "".join("2" if s[0] == "1" else s[1] for s in raw[1:])
    backward = trits(frame, n, 15*r_max+23)
    front, a = _decode(forward, PULSE[::-1], FRONT if j is None else LEAD)
    rear, b = _decode(backward, PULSE, REAR if j is None else (END,))
    return engine, Reading(front, rear, a, b if j is None else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-k", type=int, default=1, help="records before transfer")
    parser.add_argument("-j", type=int, default=1, help="records after transfer")
    args = parser.parse_args()
    print("a b   first front/rear   final front/rear   runner")
    for a, b in product((0, 1), repeat=2):
        row = launch(a, b, args.k)
        _, initial = measure(row, args.k)
        engine, final = measure(row, args.k, args.j)
        print(f"{a} {b}       {initial.front:5}/{initial.rear:<5}        "
              f"{final.front:5}/{final.rear:<5}   {engine}")


if __name__ == "__main__":
    main()
