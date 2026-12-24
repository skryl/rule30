"""Grow the addition register from a pulse and replay the repairs."""

from research.coupler.stripe_abacus.coupler_stripe_abacus import (
    TAPS, RESTORE, decode, register,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# Stripe length and carrier alignment after the western header.
WEST = (
    (12, 3, "11000111100101000"),
    (16, 2, "11000111010011100"),
    (10, 1, "11000111010001010"),
    (16, 0, "11000111100101101"),
    (12, 3, "11000111100101000"),
    (16, 0, "11000111100101101"),
)
EAST = {
    (0, 0): ("001010001010", "100010"),
    (0, 1): ("001010001100", "100010"),
    (2, 0): ("101000110011", "011011"),
    (2, 1): ("101000110011", "010001"),
}


def layout(a, b, width):
    if min(a, b) < 0 or width not in (3, 4):
        raise ValueError("use nonnegative operands and a three- or four-bit register")
    span = max(112, TAPS[width-1])
    base, offset, header = WEST[b%6]
    epoch = 192+8*(TAPS[width-1]-1)*(1 << (width-1))
    age = a%2
    charge = next(u for i in range(3)
                  if (u := epoch+a-age+i*(1 << width)) % 6 == 0)
    point = base+2*(charge+b)+3+b%2
    cap = point+span+5
    hood, right = EAST[((point+offset) % 6, age)]
    cells = (header + "".join("001010"[(j+offset)%6] for j in range(17, point-12))
             + hood + (right*(span//6+2))[:span+5] + str(cap%2))
    if len(cells) != cap+1:
        raise AssertionError("wrong edge")
    return Row(cells, start=0, left="01", right="10" if cap%2 else "01"), base, charge


def replay(a, b, width=3, backend="auto", extra=0):
    if extra < 0:
        raise ValueError("negative extra horizon")
    field, base, charge = layout(a, b, width)
    span = max(112, TAPS[width-1])
    horizon = charge+b
    # Validate the preparatory pulse. The moving detector samples only one cell.
    windows = [(4, base, 2*horizon+3+b%2+span+1)]
    for t in range(horizon+1):
        if t == charge:
            windows.append((4+t, base+t, 2*b+3+b%2+span+1))
        windows.append((4+t, base+t+4, 1))
    anchor = base+horizon+horizon%2
    for u in range(54+extra):
        windows.append((4+horizon+u, anchor, span+4+extra))
        windows.append((4+horizon+u, len(field.data)-1+4+horizon+u, 5))
    engine, values = sample(field, windows, backend)
    pulse = values[0]
    raw = "1"+str(b%2)+"0"*(2*horizon+1+b%2)
    expected = (raw+"1"*(1+2*(a%2))).ljust(len(pulse), "0")
    if pulse != expected:
        raise AssertionError("incorrect preparatory pulse")
    word = values[charge+1]
    phases, _ = register(width)
    ideal = "1"+str(b%2)+"0"*(2*b+1+b%2)+phases[a % len(phases)]
    if word != ideal:
        raise AssertionError("input layout after autonomous flight")
    signal = values[1:charge+1]+values[charge+2:horizon+3]
    if signal != ["0"]*horizon+["1"]:
        raise AssertionError("first high at the wrong tick")
    local = values[horizon+3::2]
    rims = values[horizon+4::2]
    for u, cells in enumerate(rims):
        east = len(field.data)-1+4+horizon+u
        if cells != ("0" if east%2 == 0 else "1")+("01" if east%2 == 0 else "10")*2:
            raise AssertionError(("lost edge", u))
    first = next(t for t, s in enumerate(local) if s[1:3] == "01")
    second = next(t for t, s in enumerate(local[first:]) if s[3:5] == "01")
    all_eight = next(t for t, s in enumerate(local) if s.startswith("10"*8+"1"))
    total = decode(local[all_eight], width)
    answer = (first, second, all_eight, total)
    if answer != (4+4*((a+b)%2), 9-4*((a+b)//2%2),
                  RESTORE[(a+b)%8], (a+b) % (1 << width)):
        raise AssertionError(("incorrect computation", answer))
    # Sample later spacing commands. Existence at unbounded depths is proved in Lean.
    marks = []
    for u in range(54, len(local)-4):
        s = local[u]
        j = next((i for i, c in enumerate(s) if int(c) == i%2), None)
        if j and j%2 == 0 and s[j-1:j+3] == "0010":
            if local[u+2][j-1:j+3] != "0000" or local[u+4][j] != "1":
                raise AssertionError(("failure to release", u, j))
            marks.append((u, j))
    return engine, horizon, answer, marks


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=3, choices=(3, 4))
    parser.add_argument("--a", type=int, default=5)
    parser.add_argument("--b", type=int, default=12)
    parser.add_argument("--extra", type=int, default=256)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, flight, results, later = replay(args.a, args.b, args.width, args.backend, args.extra)
    f, s, d, value = results
    print(f"{name}  flight={flight}  repairs={f},{s}  restore={d}  result={value}"
          f"  later commands observed={len(later)}")
