"""Three-entry physical lookup with an address output for the next table."""

from argparse import ArgumentParser

from research.general.lamp_stop import carrier29_rearm as reg
from research.general.orbits.orbits import sample


# Addresses are zero, one, and all counts of two or more.
CODES = {
    "000": "0ESE", "001": "0SEE", "010": "E1SE", "011": "1SEE",
    "100": "S1EE", "101": "ES1E", "110": "SE1E", "111": "ESE1",
}
WIDTH = 3566
TICKS = 2581


def script(tables):
    if not tables or any(t not in CODES for t in tables):
        raise ValueError("supply one or more three-bit tables")
    return "".join(CODES[t] for t in tables)


def observe(bits, tables, backend="auto"):
    """Use uniform raw cells and dates independent of all table entries."""
    row = reg.board(bits, script(tables))
    windows = []
    for j in range(1, len(tables)+1):
        t = 6+488*len(bits)+TICKS*j
        n = 2+715*len(bits)+WIDTH*j
        windows.append((t, t+1-n, 1))
    engine, raw = sample(row, windows, backend)
    return engine, "".join(raw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("tables", nargs="+", help="three-bit tables in execution order")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, raw = observe(args.bits, args.tables, args.backend)
    print("Engine", engine)
    print("Code", script(args.tables))
    print("Raw", raw)
    print("New counts", raw.translate(str.maketrans("01", "10")))


if __name__ == "__main__":
    main()
