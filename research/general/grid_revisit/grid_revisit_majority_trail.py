"""Read back the four most recent writes from a finite Rule 30 row."""
from argparse import ArgumentParser

from research.general.grid_revisit.grid_revisit_majority_rotor import HEADER, tiles
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

MARKERS = (
    "2002020122002122120020200212212012201220122002",
    "2002020122212122001220122002122121212121212121",
    "20020201220021221212122001220121200202001",
    "200202012221212201212220212122201",
    "200202012200212212002020021212120200121202",
    "20020201222121220012201220121202020122012200122",
    "20020201220021221212122020212122202121221",
    "20020201222121220121222020020202020",
    "2002020122002122120020200212212012201220122001",
    "2002020122212122001220122002122121212121212122",
    "20020201220021221212122001220121200212122201",
    "200202012221212201212220212122202121202",
    "200202012200212212002020021212120200121201",
    "20020201222121220012201220121202020122012200121",
    "200202012200212212121220202121212000212220",
    "20020201222121220121222020020202021",
)
PLATE = (tiles("0020"), tiles("00100"))


def pin(j):
    """Position of the zero-based write operand."""
    return -497-76*j


def prepare(bits):
    raw = HEADER+PLATE[0]*5+"".join(PLATE[int(b)] for b in binary(bits))
    width = len(raw)
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    return Row(f"{x % (1 << width):0{width}b}", 1-width)


def load(bits):
    row = prepare("0"*len(binary(bits)))
    text = bytearray(row.data, "ascii")
    for j, b in enumerate(bits.encode()):
        text[pin(j)-row.start] = b
    return Row(text.decode(), row.start)


def observe(row, count, backend="auto"):
    if count < 0:
        raise ValueError("negative length")
    windows = []
    for j in range(count+1):
        # Three pulses precede the marker at each completed write.
        n = 452+76*j
        start = 268+48*j
        windows.extend((t, t-n+1, 2) for t in range(start, start+47))
    engine, pairs = sample(row, windows, backend)
    result = []
    for i in range(0, len(pairs), 47):
        trace = "".join(str(min(int(w, 2), 2)) for w in pairs[i:i+47])
        matches = [k for k, m in enumerate(MARKERS) if trace.startswith(m)]
        if len(matches) != 1:
            raise RuntimeError("no unique four-bit marker")
        result.append(f"{matches[0]:04b}")
    return engine, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    args = parser.parse_args()
    name, trace = observe(load(args.bits), len(args.bits))
    print(name, *trace)
