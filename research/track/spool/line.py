"""Closed mixed eight-rule family and a literal test of its receivers.

The full observation clock is far too large to run. The slot replay uses
the dual contacts proved in Lean. The receiver replay uses a short
translation and evolves every Rule 30 cell in the sampled cones.
"""
from argparse import ArgumentParser

from research.track.spool.depth import clock_index, layout
from research.track.spool.track_spool import X, epoch
from research.track.spool.window import X_BANK, Y_BANK, initial


def stop(d):
    return 3*d + 5


def banks(d, k):
    """Number of active pairs, cold letters and fixed pairs."""
    if k <= d+1:
        return 1 << (d+k), 1 << (d+1-k), 1 << (d+k)
    cold = 1 << max(3*d+3-k, 0) if k < stop(d) else 0
    return 1 << (d+1+k), cold, 0


def project(d, k, y, b, *, cut=-1):
    """Project the full physical field using the proven copy values.

    When cut is supplied, require all b-dependent ranks to be fresh.
    This checks the address property used by Line.causal.
    """
    n, m, stock = banks(d, k)
    high = clock_index(n, y)

    def contact(index, rail=True):
        if not cut < index <= high:
            raise AssertionError((cut, index, high))
        return b if rail else 1-b

    cursor = 1 if k <= d+1 or k == 3*d+4 else contact(14*n+1 if y else 9*n)
    chunks = []
    for size, marks in layout(n, m, y):
        block = ["0"]*size
        for rail, index, offset in marks:
            block[offset] = str(contact(index, rail))
        if "1" in block:
            chunks.append("".join(block))
    # Period-five stock has phase 4 on the Y suffix and 0 on X.
    suffix = "".join(str(int((4*y-i) % 5 < 3)) for i in (Y_BANK if y else X_BANK))
    return "".join(chunks) + suffix*stock, 4*cursor


def trial(d, b, extra=0):
    if d < 0 or b not in (0, 1) or extra < 0:
        raise ValueError("Expected d≥0, b in {0,1} and extra≥0.")
    tape = (X[0] + X[b])*(1 << d) + "".join(X)*(1 << d)
    phase = 4
    last_x = -1
    for e in range(2*(stop(d)+extra)+1):
        k, y = divmod(e, 2)
        measured = project(d, k, y, b, cut=last_x)
        if (tape, phase) != measured:
            raise AssertionError((d, b, e, len(tape), phase))
        index = clock_index(banks(d, k)[0], y)
        yield e, index, tape, phase
        if not y:
            last_x = index
        tape, phase = epoch(tape, phase)


def load(b, z=252, marked=True):
    row = initial("01", anchor=z).set(z-12, b)
    return row.set(z+30, 0) if marked else row


def first(b, z=252, marked=True, edit=None):
    """Literal first triple, with an optional (time, bit) contact edit."""
    row = load(b, z, marked)
    if edit and (edit[0] < 0 or edit[0] % 6 or edit[0] >= 3*(z-12)):
        raise ValueError("Edit on a six-tick gate boundary before the deadline.")
    for t in range(3*(z-12)+126):
        if edit and edit[0] == t:
            row = row.set(z-12-t//3, edit[1])
        if row.alarm():
            return t
        row = row.run(1)
    return None


def flag(row, t, candidate):
    """Check a candidate center using a finite eastward discrepancy test."""
    def differs(i):
        return row[i] != int((2+3*t-i) % 5 < 3)

    tip = candidate + 30 + t
    return differs(tip) and not any(differs(tip+1+r) for r in range(2*t+42))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, choices=range(3))
    args = parser.parse_args()
    print("Full slot check against cyclic-tag pops. Rank times are symbolic.")
    for b in (0, 1):
        print(f"b = {b}")
        for e, index, tape, phase in trial(args.d, b):
            print(f"  pass {e:2}  stamp({index:6})  phase {phase}  bits {len(tape):7}")
    print("Separate literal receiver replay with z = 252, deadline = 720")
    for tag in (False, True):
        for b in (0, 1):
            hit = first(b, marked=tag)
            print(f"  marked {tag!s:5}  b = {b}  first triple {hit or 'absent through 845'}")


if __name__ == "__main__":
    main()
