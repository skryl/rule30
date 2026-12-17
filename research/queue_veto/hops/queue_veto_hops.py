"""Rebuild the narrowed eleven-bit bands of the two-hop late route."""
from research.watch_head_canal.overview.watch_head_canal import CLOCK

LOW = 0x5b81c8393ac16c9614be5927af46e5e17e22f16
HIGH = LOW ^ (1 << 101)
OTHER = 0xf81c8393ac16e9614be5927af46e5e17e22f16
LOSS = ("010010011101000000111100100000000000000010000000000000000011"
        "000011110000100010110011100001001000100001000000011100000110"
        "001111111100101010000000000011100100110000000010011")
LOW_LOSS = ("00010111010101000000000010010000011100000001010010111100"
            "10100001000011001000000000000000000000000000000000")


def rows(seed, width, losses):
    n = width+1
    states = {seed % 2**width + (a << width) for a in (0, 1)}
    yield n, states
    for t, loss in enumerate(losses):
        c = CLOCK >> ((11+t) % 13) & 1
        assert c or all(z % 2 == 0 for z in states)
        states = {((2*y+c) ^ (y | y >> 1)) % (1 << (n-int(loss)))
                  for z in states for y in (z, z+2**n)}
        n -= int(loss)
        yield n, states


def cell(n, states, shift):
    fixed = n-shift-11
    prefix = (min(states) >> shift) % (1 << fixed)
    assert all((x >> shift) % (1 << fixed) == prefix for x in states)
    endings = sorted(x >> (n-11) for x in states)
    tail = ",".join(map(str, endings))
    return f"⟨{fixed},{prefix:#x},[{tail}]⟩"


def section(rows, name, start, stop, shift):
    data = [cell(n, states, shift) for n, states in rows[start:stop+1]]
    return (f"def {name} : Band := {data[0]}\n"
            f"def {name}End : Band := {data[-1]}\n"
            f"def {name}Path : List Band :=\n  ["+",\n   ".join(data[1:-1])+"]\n")


def high_table():
    data = list(rows(HIGH, 151, LOSS))
    return "\n".join(section(data, *v) for v in (
        ("one", 0, 53, 0), ("two", 53, 106, 41), ("three", 106, 171, 82)))


def low_table():
    data = list(rows(LOW, 117, LOW_LOSS))
    return "\n".join(section(data, *v) for v in (
        ("west", 0, 53, 0), ("east", 53, 106, 41)))


if __name__ == "__main__":
    print(high_table())
    print(low_table())
