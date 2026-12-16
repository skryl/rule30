"""Information that one uniform Rule 110 return must preserve in Rule 30.

The independent count below uses the local Rule 110 table, not the tiling
recurrence in Lean. Only inputs producing an all-high row are counted.
"""
import argparse


def histories(width, boundary):
    """Count predecessors of the fixed output in O(width) small-state steps.

    Pair ab goes to bc iff Rule110(a,b,c) = 1. A ring closes the walk;
    a strip starts and ends next to zero. For the full line we also
    prescribe a high at site -1, which fixes the first input bit to 1.
    """
    if width < 1 or boundary not in ("line", "strip", "ring"):
        raise ValueError("expected positive width and line, strip or ring")
    starts = {"line": (1,), "strip": (0, 1), "ring": range(4)}
    edges = [(i >> 1, i & 3) for i in range(8) if (110 >> i) & 1]
    total = 0
    for start in starts[boundary]:
        ways = [0] * 4
        ways[start] = 1
        for _ in range(width):
            nxt = [0] * 4
            for a, b in edges:
                nxt[b] += ways[a]
            ways = nxt
        total += ways[start] if boundary == "ring" else ways[0] + ways[2]
    return total


def minimum_reserved(width, boundary, ticks, drift):
    """Necessary number of extra history sites in the returning packet."""
    if ticks < 0:
        raise ValueError("negative tick count")
    needed = (histories(width, boundary) - 1).bit_length()
    return max(0, needed - abs(ticks - drift))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("width", type=int)
    ap.add_argument("boundary", choices=("line", "strip", "ring"))
    ap.add_argument("ticks", type=int)
    ap.add_argument("drift", type=int, help="negative for a westward shift")
    args = ap.parse_args()
    if args.width < 1 or args.ticks < 0:
        ap.error("positive width and nonnegative tick count required")
    n, mode, t, d = args.width, args.boundary, args.ticks, args.drift
    count = histories(n, mode)
    print("Inputs with one common output:", count)
    print("Required bits:", (count - 1).bit_length())
    print("Maximum exposed bits:", abs(t - d))
    print("Extra sites required, at least:", minimum_reserved(n, mode, t, d))
    print("Meeting this lower bound does not establish a working code.")


if __name__ == "__main__":
    main()
