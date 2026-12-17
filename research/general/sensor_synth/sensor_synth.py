"""Compile and independently replay finite traces of the rescan controller."""

import argparse
from random import Random

from research.general.sensor_orbit.sensor_orbit import flag, replay


# Each of the 256 entries occupies 13 bits, in increasing target order.
TABLE = int(
    "13810808a04608581d83de0fc0040e580461ca09484e84f607a03a83f81fa2360eb82380e043"
    "a03c882849e20212003883ce38407001f010a012026845878041e08292b83860820e410309a6"
    "00e027807823a95604c87c896280609287981fe10a04f8e88efa4be03d840811a02600e82284"
    "0a07e04484f023e74e0408ed026220c01c03983b204e202a0e871204c0ef8f990a61de09f934"
    "81164140e589680420f60728fd820639c024926937ee4607b915012287401c89181e246e3c29"
    "f590e025601d89e892a1fc1269c580001c2088879026008408680083ea0740f282780221fe00"
    "783d020209204e8e3007e00408b848810e13e0e8097882a03a07991b0f4223c03c0818080024"
    "00f91c843040a00484d021013200800f87863f402390d81ea1d4094099072284a11c09f83a20"
    "ec86008f80ee3b20f984b004a3821c080880400ee00387a81200442541d107ba0960098f580e"
    "24b24f83c680e61364ce80704229fe0959fd076a1120218ed83da3ba23789d87de1261399f38"
    "ff00fa4a6a0f896a3c4049843008285a0e011a913e79642001c881a72c3f69010e0a7fa",
    16,
)
# Two free bits in the delayed half adder, at physical sites 5656 and 5696.
ADDER = int(
    "3fe104a5226adb8356dd04260000007a2c2f717b81d120000000000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000001000000000000"
    "0000000001000000000006e133f2544307657926048aecaf5305c1f202000000000000000000"
    "00002096cef3c8f0000000000000000000000000000000000000000000000000000000000000"
    "00000000000000000501b139ad8a6a12888723c6036c06ef710558f2ec3d47829b6483833693"
    "a84113ebf792be1a78130b5a6173ad43e32a20000000000000000002ffc61ab8410d9430c64b"
    "3f5068cc80e9618e9c1f0049efd68b03c0000000000000100000000000000200000000000000"
    "000000000000000000000000000000000000003d7df9bf3291214fafa45a8184f275664f4a0f"
    "0800000000000000000000000000000000000000000000000000000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000000000000000000"
    "0000000000000000000000004000000000000000000000000000000800000400000000000000"
    "0000000000000000000000000000000000000000000000000000000000000000000000200000"
    "00000000000000000000000000000000000000000000264c671f76d838100000000000000000"
    "000000000000000000004000000000000000011dd39048cdb4255d74c6224f6372099a562792"
    "2cc44547dd7a0b7a5439cf61ff5d3b2548725301414e8edc2b9c000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000000000000000000"
    "0000000000000000000000000000000000000000000000000000000000000000000000000000"
    "0000000000000000007fa",
    16,
)
PREFIX = int(
    "15f25685b352f810ab019a479adebaac65e1a5c562d099a2220aa66d8818c60f146412ce"
    "11af7bc7fcec273a6f0a5e",
    16,
)


def compile_byte(u):
    return (TABLE >> (13*u)) & 8191


def matched(data, target):
    """Run the exact integer update until the first discrepancy."""
    word = (data << 4) | 5
    for n, bit in enumerate(target):
        if flag(word) != bit:
            return n
        if n+1 < len(target):
            word = (word << 373) | PREFIX
            for _ in range(373):
                word ^= (word >> 1) | (word >> 2)
    return len(target)


def search(target, limit, seed):
    """Use the table first. Longer requests use bounded trial and replay."""
    value = sum(v << i for i, v in enumerate(target[:8]))
    data = compile_byte(value)
    n = matched(data, target)
    if n == len(target):
        return data
    assert n >= 8
    rng = Random(seed)
    rate = 108
    attempts = 0
    history = []
    best = 0
    stalls = 0
    while n < len(target) and attempts < limit:
        if n > best:
            best = n
            stalls = 0
            checkpoint = (data, rate, n)
            saved = history.copy()
        else:
            stalls += 1
        j = round(rate*n + rng.uniform(-145, 55))
        for k in range(min(26, limit-attempts)):
            j = max(13, min(j, 373*n+2))
            patch = 1 if k < 6 else rng.getrandbits(8+rng.randrange(220)) | 1
            other = data ^ (patch << j)
            attempts += 1
            i = matched(other, target)
            if i > n:
                stalls = max(0, stalls-2)
                history.append((data, rate, n))
                data = other
                rate = 0.8*rate + 0.2*j/n
                n = i
                break
            if i == n and k >= 9 and j < rate*(n-1):
                data = other
            if k % 12 == 11:
                j = round(n*rate + rng.uniform(-40, 40)*n**0.5)
            elif i == n:
                j -= rng.randint(10, 155)
            else:
                j += round((n-i)*rng.uniform(18, 70) + rng.uniform(-110, 70))
        else:
            if history:
                steps = 1 if stalls < 3 else rng.randrange(1, min(5, len(history)+1))
                for _ in range(steps):
                    data, rate, n = history.pop()
                if n < best-10:
                    data, rate, n = checkpoint
                    history = saved.copy()
                    stalls = 0
            else:
                rate = rng.uniform(85, 135)
    if n < len(target):
        raise SystemExit(f"Stopped after {attempts} trials. Longest prefix found was {best}.")
    return data


def half_adder(a, b):
    data = ADDER | (a << 5651) | (b << 5691)
    target = [0]*63 + [a ^ b, a & b, 1-(a & b), 1-a, 1-(a | b), b, a, a, 1-a]
    return data, target


def check():
    for u in range(256):
        target = [(u >> i) & 1 for i in range(8)]
        assert matched(compile_byte(u), target) == 8
    for i in range(4):
        data, target = half_adder(i & 1, i >> 1)
        assert matched(data, target) == 72
    print("Checked all 256 eight-round traces and all four half-adder settings.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--adder", nargs=2, type=int, metavar=("A", "B"))
    group.add_argument("--trace", default="01100000")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--limit", type=int, default=2000)
    args = parser.parse_args()
    if args.check:
        check()
        return
    if args.adder:
        if any(x not in (0, 1) for x in args.adder):
            parser.error("use a binary digit for each input")
        data, target = half_adder(*args.adder)
    else:
        if not args.trace or set(args.trace)-{"0", "1"} or args.limit < 1:
            parser.error("use a nonempty binary trace and a positive trial limit")
        target = list(map(int, args.trace))
        data = search(target, args.limit, args.seed)
        print("Data word, lowest bit at site 5", hex(data))
    bits = format(data, "013b")[::-1]
    experiment = replay(bits, len(target), 0)
    assert experiment["trace"] == "".join(map(str, target))
    print("Trace", experiment["trace"])
    print("Reports", experiment["hits"])


if __name__ == "__main__":
    main()
