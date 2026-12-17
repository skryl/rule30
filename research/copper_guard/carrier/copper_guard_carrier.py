"""A stationary 00111 report on two-bit, 48-cell Rule 30 packets."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

SIGNAL = "00111"


def packet(flag, data):
    """West to east. The low bit of each integer is at its eastern end."""
    east = 0xA6D29B if flag else 0xA6D29A
    west = 0x4A6929 if data else 0x4A69B4
    return f"{west:024b}{east:024b}"


def install(flags, data):
    if len(binary(flags)) != len(binary(data)):
        raise ValueError("one data bit per flag")
    tape = "".join(packet(f == "1", d == "1") for f, d in zip(flags[::-1], data[::-1]))
    blank = packet(False, False)
    return Row(tape, 1-len(tape), blank[::-1], blank)


def load(tape):
    """Use None for the control and Boolean values for ordinary letters."""
    flags = "".join("10" if b is None else "00" for b in tape)
    data = "".join("00" if b is None else "1"+str(int(b)) for b in tape)
    return install(flags, data)


def listen(row, through, *, station=0, flip=None, backend="auto"):
    mode, cells = sample(row, ((t, station, 1) for t in range(through+5)), backend, flip=flip)
    trace = "".join(cells)
    return mode, trace, [i for i in range(through+1) if trace.startswith(SIGNAL, i)]


if __name__ == "__main__":
    flags, data = "0010011", "1010010"
    x = install(flags, data)
    end = len(flags)*48+96
    mode, trace, reports = listen(x, end)
    print(mode, reports, trace[24:len(flags)*48:48])
    for t in range(0, 97, 12):
        _, _, reports = listen(x, end, flip=(t, t-96))
        print(f"veto at tick {t:2d}, site {t-96:3d}", reports)
