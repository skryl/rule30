"""Check generated three-register commands and a causal link to digit four."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion as fusion
from research.general.rule30.rule30 import Row

ROOT = fusion.transfer.wave.REPO_ROOT / "Rule30"
MENU = "BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionMenu.lean"
ADDRESS = (1152527, 5733981)
PULSES = (0xaed85a, 0xf282ac)
FLIGHT = 2863897


@lru_cache(maxsize=2)
def words(path):
    return tuple(int(x, 16) for x in re.findall(r"=> 0x([a-f0-9]+)", (ROOT/path).read_text()))


def target(c, d=0, e=0):
    return words("BobbinLogicTailPrimeEpochForkData.lean")[c+2*d+4*e]


def commands(h):
    if h not in range(16):
        raise ValueError("truth table out of range")
    key = words(MENU)[h]
    return "".join(str((key >> (2*i)) & 3) for i in range(44))


def emit():
    for row in fusion.charged_words():
        print(row)
    for y in words("BobbinLogicTailPrimeEpochForkData.lean"):
        print(f"{y>>6:07582b}"[::-1])


def rebuild(path):
    result = {}
    for line in Path(path).read_text().splitlines():
        h, seq = line.split()
        result[int(h)] = seq
    if len(result) != 16 or any(result[h] != commands(h) for h in range(16)):
        raise AssertionError("command library mismatch")
    return len(result)


def extended(c):
    """Extend the known 24-tick profile until the next permanently low ray."""
    n = ADDRESS[c]
    x = target(c)
    a = b = 0
    for i in range(24):
        a |= (x >> 7586 & 1) << i
        b |= (x >> 7587 & 1) << i
        q = (3, 0, 2)[i % 3]
        z = ((x >> 6) << 2) + q
        y = z ^ (z >> 1 | x >> 6)
        x = y << 6
    bits = bytearray(n)
    bits[:7588] = f"{target(c):07588b}"[::-1].encode()
    mask = (1 << 24)-1
    for j in range(7588, n):
        if not b:
            raise AssertionError(("earlier guard", j))
        w = a ^ b
        z = (w << 1 & mask) | (w >> 23)
        live = mask ^ ((b << 1 & mask) | (b >> 23))
        for shift in (1, 2, 4, 8, 16):
            z ^= live & ((z << shift) | (z >> (24-shift)))
            live &= (live << shift) | (live >> (24-shift))
        bits[j] = 48+(z & 1)
        a, b = b, z
    if (a, b) != (PULSES[c], 0):
        raise AssertionError("fourth address")
    return bits.decode()


def verify_menu(backend="auto", bank=False, checks=range(16), direct=False):
    """Both dates, all four settled input records, and a fixed periodic west."""
    anchor = -12*204
    base = 360+(213900 if bank else 8436)
    cases = 0
    for h, i in product((0,) if direct else checks, range(2)):
        code = "20230113211313023302302302302302302302302302" if direct else commands(h)
        west = fusion.autonomous_prefix("30002"*(12*(1-i))+code)
        for u, v in product(range(2), repeat=2):
            c, d = (1, int(not (u or v))) if direct else (u, v)
            seed = fusion.charged_words()[2*u+v]
            row = fusion.join(Row(seed), 0, west, -6-anchor)
            low, high = ((115, 6185) if c else (121, 1706))
            e = (1-i) ^ ((h >> (2*c+d)) & 1)
            tests = []
            for t in range(base, base+48, 6):
                tests.extend([(t, anchor-t+65, 1), (t, anchor-t+low, 1),
                              (t, anchor-t+high-2, 3), (t+1, anchor-t+high-1, 1),
                              (t+2, anchor-t+high, 2), (t+3, anchor-t+high, 1)])
            engine, data = fusion.clock.probe(row, tests, backend)
            for k in range(8):
                a, b, entry, write, copy, clear = data[6*k:6*k+6]
                if a+b+entry != f"{c}{d}{d & c}0{e}":
                    raise AssertionError(("phase", h, i, c, d, e, k, a+b+entry))
                w = e ^ (d & c)
                if int(write) != w or int(copy[0]) != 1-w or int(clear) != (w & (1-int(copy[1]))):
                    raise AssertionError(("E write", k))
                d, e = 1-d, e ^ d
            cases += 1
    return engine, cases


def launches(c):
    for k in range(8):
        d, e = k % 2, k//2 % 2
        if c:
            yield 6*k+1, 6185, FLIGHT, e ^ d, 1
        else:
            yield 6*k+2, 1709, 575408, e & d, 0
            yield 6*k+5, 1709, 575408, e ^ d, 0


def verify_fourth(c, *, backend="auto", flight=False):
    if c not in range(2):
        raise ValueError("one selector bit required")
    line = extended(c)
    n = len(line)
    low, high = ((115, 6185) if c else (121, 1706))
    last = 0
    for old in range(2):
        row = Row(line+str(old)+"00101", 0, fusion.TILE[::-1])
        tests = [(24, -24, n)]
        tests += [(i, n-i-2, 3) for i in range(49)]
        tests += [(i, j-i, 1) for i in range(0, 49, 6) for j in (low, high)]
        if flight and not old:
            for t, src, delay, _, _ in launches(c):
                r = t+delay
                tests += [(t, src-t, 1), (r, n-r-2, 3), (r+1, n-r-1, 1),
                          (r+2, n-r, 2), (r+3, n-r, 1)]
        engine, data = fusion.clock.probe(row, tests, backend)
        last = max(last, max(t for t, _, _ in tests))
        if data[0] != line:
            raise AssertionError("24-tick prefix mismatch")
        bit = old
        for i, obs in enumerate(data[1:50]):
            pulse = PULSES[c] >> (i % 24) & 1
            if obs != f"{pulse}0{bit}":
                raise AssertionError(("fourth pulse", i, obs))
            if i % 6 == 0:
                k = i//6
                d, e = map(int, data[50+2*k:52+2*k])
                if (-(d+2*e)) % 4+4*bit != (4*old-k) % 8:
                    raise AssertionError(("count", k, d, e, bit))
            bit ^= pulse
        if flight and not old:
            for k, (_, _, _, s, mask) in enumerate(launches(c)):
                r, entry, write, copy, clear = data[68+5*k:73+5*k]
                if int(r) != s or entry[:2] != f"{s ^ mask}0":
                    raise AssertionError(("long path", k))
                v = int(entry[2]) ^ s ^ mask
                if int(write) != v or int(copy[0]) != 1-v or int(clear) != (v & (1-int(copy[1]))):
                    raise AssertionError(("following write", k))
    return engine, n, last


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    p.add_argument("--emit", action="store_true")
    p.add_argument("--rebuild")
    p.add_argument("--zero", action="store_true")
    p.add_argument("--menu", action="store_true")
    p.add_argument("--bank", action="store_true")
    p.add_argument("--flight", action="store_true")
    p.add_argument("--fourth", type=int)
    a = p.parse_args()
    if a.emit:
        emit()
    elif a.rebuild:
        print(rebuild(a.rebuild))
    elif a.menu or a.zero:
        print(verify_menu(a.backend, a.bank, direct=a.zero))
    elif a.fourth is not None:
        print(verify_fourth(a.fourth, backend=a.backend, flight=a.flight))


if __name__ == "__main__":
    main()
