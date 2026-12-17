"""Replay a comparison scan and the reversible instructions it selects.

This uses the head of the general construction, independently of
the large Spool timetable. The small two-visit circuit is separate.
"""
import argparse
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


# Bit zero first. The low four index bits name the first instruction.
CODES = (
    0x4EA36C01034, 0x62388D3913D, 0x6675F7E8678, 0xC3D551A8CC6,
    0xDC889A98000, 0x590356443E4, 0xD11866AAC7D, 0x87249A2AE20,
    0x648D64E92A0, 0x3AC18480FA8, 0x075E970E9D4, 0x90FB0DE0C0C,
    0x810DB1D3260, 0x5724C5377F4, 0xBB5BECD6240, 0x3656000AB50,
    0x9DC772C6EC2, 0xD2A30625AE8, 0x67D551A7500, 0xAA75F7A9158,
    0xEEDB79D3760, 0xFF40A746740, 0xCB3AE7E9A00, 0xF5186117106,
    0xBEC195494AA, 0xAA3DFB9DCD0, 0x83A60CF92D0, 0x1D529B0EB80,
    0x8B2430834C8, 0x47D572645B0, 0x471F4CC0988, 0x0A719543980,
    0x998A0817980, 0x982AAE58A00, 0x5E1F6A52E24, 0xB1CFDF486DC,
    0xD1776566C90, 0xAAA9F3F4F60, 0x8AAE859957A, 0x0BCA6582140,
    0x818FEA1306C, 0x2D6AE5D71B0, 0x5D9A99AF7E2, 0x1C659222400,
    0xAA80D531980, 0x6B19AA31900, 0xD8CA2CCAEE0, 0xF948C316580,
    0x3C2AAE57338, 0x558A0856EA0, 0x4E3020B7920, 0x55E08721BC8,
    0x6CA94E40C4C, 0x2D777EA68C8, 0x34FF0433CD6, 0x5EAE9FB6B4C,
    0xE1E2FB1346F, 0xEDE0D944ACC, 0x1FA2990FA1E, 0xA5EE127B450,
    0x2790FD3ACDD, 0xCF416572D80, 0xA19AAAF4914, 0x77AC8EB0FB8,
    0x23776564000, 0x1124862C890, 0x2E889A99360, 0x9356B1BF3B0,
    0xE48AB1E4420, 0xE2AE4756508, 0xA8335411200, 0x615910DBDFA,
    0x779AA289B00, 0x1080D5F57D0, 0x695AD4B0800, 0xB887CB07DC8,
    0x74464F163BA, 0xDBE0C44B650, 0xDF9A9E4C9EC, 0x5CCF1A0C336,
    0xA6FCA9BBC1A, 0x00BF58B9880, 0x55560C0B080, 0xD2888159730,
    0x1D51B8A9AF4, 0xB7754FA0686, 0x4D5EE51DD80, 0x54335463900,
    0xD53AFBD48AC, 0x739AA25B657, 0xCC848AEEBD4, 0x555AD4385B7,
    0xE55A1548800, 0x70464F6ADD0, 0x57905A3073C, 0xBA778E57B9C,
    0x2EE79955382, 0x34C51816400, 0x75517A66A84, 0xCB00FBCC329,
    0x57CCABEEDF0, 0xB2A11AE2240, 0x1030D24C568, 0x48A0302266C,
    0x1190F2B8BC0, 0x641EB928C64, 0x4049362D3BD, 0x42B880E9D88,
    0xFBC46AF5334, 0xF6FB0C42650, 0xA1A62D3BB40, 0x46659C12600,
    0x78DB65D51D8, 0x0AE79EE8EF8, 0xF4359A7DE80, 0xA15160494B0,
    0x9EA6EF24204, 0xABCCAB9C680, 0xB75FCFDD993, 0x8430D243ECE,
    0xD01EA41EED9, 0x1AC5DDF50E4, 0x5EB8B728086, 0x2475DEFBD44,
    0x52FB0A3FACA, 0x6FC46AFFC21, 0x12659F2ECAF, 0x4F37D03265D,
    0x9B729B16D40, 0x413E6AB6B54, 0x7E7015ECF92, 0x1E1D04ECB90,
    0x88655D76400, 0x2AC5042B750, 0xEE6F0D47400, 0x2FE15BE1126,
    0xAE97D437B48, 0x122DBE15900, 0x695AC7F34C0, 0xA3A0B3923B8,
    0x82D8A665A00, 0x815E40D7600, 0xA2DFD8160D0, 0x3E1227B3A00,
    0xC53E7B7F050, 0x55C20462328, 0xD2951A28E40, 0x121F26BB532,
    0xEF7F2A0A82E, 0x8C655DA49A8, 0x9BE146D7398, 0xE53A220AF1B,
    0xEDD241EA600, 0x7D6828AB900, 0x66204AAA3A0, 0x826F3FE9C00,
    0x1D5E43E23D8, 0xF6DB59FBF58, 0xFA1227895AC, 0x96DFDE0E968,
    0xF8A168F162A, 0x7C59F306D2C, 0xA265665081C, 0xE05D66F05E1,
    0x96A52B4F600, 0x337B751142B, 0xBFB6C9D2C42, 0xA14748D7F78,
    0x96A5380CB38, 0x99DFB555C40, 0x55660421C22, 0x9EFEDCB43A3,
    0x38BB2183860, 0xC1443540464, 0x9F8ED613180, 0x0E01CBAAA2E,
    0x6F04F21F3F0, 0xE2AD64F1440, 0xE39A6DDDA00, 0x5A11ED84BAC,
    0x477834F8234, 0xAAA52BC7A48, 0xBD477F16270, 0xDB8A21042B8,
    0x5C5F4C6DC46, 0x7D90C016380, 0x6101234BC5C, 0xC16604AF75B,
    0x8D443530AA6, 0x63884ACA44F, 0x0A01F45E41E, 0x3E7E1E18D44,
    0x7EF24E2CD9E, 0x74DBCF7CB36, 0x557F2ACE640, 0xD86F02C5322,
    0x8BB9B0E9C45, 0x1AA5EAB7600, 0x043B950ACC8, 0xAD04F5C0534,
    0x7D27599A400, 0xE2A1BC1DC20, 0xC744DE7C780, 0x72BBCACF559,
    0x15574E63AA4, 0xD7D2444E81C, 0x8F01D4D06C0, 0x786F3976C80,
    0xA8DB3AC880A, 0xB82A8D9BA40, 0x94E655CE600, 0x30BE9A8D200,
    0x241F3BB49A0, 0x8FB9B09522E, 0x0904F3BD9A0, 0x903B95003DE,
    0x7EA1BF28800, 0x0924A6040A4, 0x3EBBCABFB98, 0x9C77B535BB0,
    0x282DBBB17E2, 0x0154B6E61C8, 0xBC6CA653300, 0x0DA0403ACC2,
    0x44A41329DA0, 0xB8E0B33F674, 0x2735D335100, 0x5E65550B6EA,
    0x206561B3610, 0xA86FA5CF8C3, 0x5E59D2C4480, 0xED9A60D1350,
    0x5D2027E9F2F, 0x05EDD876A52, 0x607129ECE40, 0xF5FE0BA1BE1,
    0x70FE2B2F930, 0x439359ACC00, 0xCA5F4D83B00, 0x1BEB054D3F6,
    0xC9A9FFF54A8, 0xF58E6ABC640, 0x06B73CE9A70, 0x8853714F040,
    0xA330E5F3CC8, 0x458871A8460, 0xB99A63ED900, 0xB0C82FCD9A2,
    0xC1EDD84C400, 0x692021F1694, 0xF1FE34555D1, 0xC181E1E72B8,
    0x8790C689360, 0xF25FBFC533D, 0xE414FAB2C08, 0x2F0FB529712,
)


def bits(n, width):
    return f"{n:0{width}b}"[::-1]


def instructions(low, high):
    if len(low) != len(high) or any(x not in range(16) for x in (*low, *high)):
        raise ValueError("two equal-length streams of four-bit instructions required")
    return "".join(bits(CODES[16*y+x], 44) for x, y in zip(low, high))


def pack(wanted):
    """Set ray -3-i at time floor(i/2), from right to left by prefix XOR."""
    n = (len(wanted)+1)//2
    mask = (1 << n)-1
    prev = east = 0
    raw = []
    for i, bit in enumerate(wanted):
        x = ((prev | east) << 1) & mask
        stride = 1
        while stride < n:
            x ^= (x << stride) & mask
            stride *= 2
        if ((x >> (i//2)) & 1) != bit:
            x ^= mask
        raw.append(str(x & 1))
        east, prev = prev, x
    return "".join(reversed(raw))


def layout(checks, low, high):
    values = []
    for d, p, q in checks:
        if any(x not in (0, 1) for x in (d, p, q)):
            raise ValueError("expected bits")
        values.extend((0, q, p ^ q, d ^ (p | q)))
    phase = 0
    for flag in "1"+instructions(low, high)+"0000":
        values.extend((0, phase ^ int(flag)))
        phase = int(flag)
    return pack(values)


def image(x):
    d, p, q, g = map(int, bits(x, 4))
    return x ^ (g & (p == q))


def probes(t, d, p, q, flag):
    """Three successive rows through one two-tick comparison."""
    j = -6-t
    next_flag = d ^ (flag & (p == q))
    return [
        (t, j, f"{d}{p}{q}0{flag}"),
        (t+1, j+1, f"{d ^ (p | q)}{p ^ q}{q ^ flag}"),
        (t+2, j+2, str(next_flag)),
    ]


def check(row, wanted, backend, flip=None):
    wanted.sort()
    windows = [(t, j, len(word)) for t, j, word in wanted]
    engine, data = sample(row, windows, backend, flip=flip)
    for (t, j, word), got in zip(wanted, data, strict=True):
        assert word == got, (t, j, word, got)
    return engine


def replay(checks, low, high, enable, *, backend="auto", edit=False, tail=""):
    if enable not in (0, 1):
        raise ValueError("one enable bit required")
    mem = layout(checks, low, high)
    row = Row(mem+str(enable)+binary(tail), -2-len(mem))
    expected = []
    flag = enable
    for i, (d, p, q) in enumerate(checks):
        expected += probes(2*i, d, p, q, flag)
        flag = d ^ (flag & (p == q))
    launch = 2*len(checks)
    expected.append((launch, -2-launch, str(flag)))
    intervention = (launch, -2-launch) if edit else None
    flag ^= int(edit)
    out = []
    for i, instr in enumerate(high if flag else low):
        t = launch+47+44*i
        j = 12-t
        d, p, q, g = map(int, bits(instr, 4))
        expected.extend([
            (t, j, bits(instr, 4)+"0000"),
            (t+1, j+1, f"{d ^ (p | q)}{p ^ (q | g)}{q ^ g}"),
            (t+2, j+2, bits(image(instr), 4)),
        ])
        out.append(image(instr))
    engine = check(row, expected, backend, intervention)
    return engine, flag, out


def compact(d, p, q, a, b, *, repeats=0, backend="auto"):
    """Two genuine visits to the same comparison record."""
    if any(x not in (0, 1) for x in (d, p, q, a, b)) or repeats < 0:
        raise ValueError("expected five bits and nonnegative repeats")
    row = Row(f"{d}{p}{q}0{b}{a}"+bits(0x40000001, 31), -6)
    expected = []
    for r in range(repeats+1):
        # A numerically checked return. Lean allows a multiple of this period.
        origin = r*32768
        expected.append((origin, origin-6, row.data))
        for t, flag in [(0, b), (16, b ^ a)]:
            expected.append((origin+t, origin+t-6, f"{d}{p}{q}0{flag}{a}"))
            expected.extend((origin+t+s, origin+t+j, word)
                            for s, j, word in probes(0, d, p, q, flag))
    return check(row, expected, backend)


def full(backend):
    low = [n % 16 for n in range(256)]
    high = [n // 16 for n in range(256)]
    checks = [(0, i % 2, i % 2) for i in range(257)]
    for b in (0, 1):
        for edit in (False, True):
            name, flag, data = replay(checks, low, high, b, edit=edit, backend=backend)
            assert flag == b ^ edit and len(data) == 256
            print(name, "diagnostic" if edit else "ordinary", "flag", flag,
                  "checks", len(checks), "instructions", len(data))
    for case in product(range(2), repeat=5):
        name = compact(*case, backend=backend)
    print(name, "32 two-visit inputs")
    print(compact(0, 1, 1, 1, 0, repeats=2, backend=backend), "through tick 65554")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    if args.all:
        full(args.backend)
    else:
        for enable in (0, 1):
            print("enable", enable, replay([(0, 1, 1), (0, 0, 0)],
                                            [0, 6], [8, 14], enable, backend=args.backend))
