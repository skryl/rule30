"""Finite checks of the marker argument and the pop-accounting inequality.

Use small eight-rule payloads. No large interpreter or physical
recording is constructed. The command counts are literal tag steps.
"""
from research.bobbin.logic_blocks.bobbin_logic_blocks import Queue, eight, weave


def phase_four(payload, letters):
    """Reach phase four from a phase-zero word ending in a true letter."""
    if not payload or not letters.endswith("1"):
        raise ValueError("a payload and a final true letter are required")
    padded = "".join(b + "0" for b in letters[:-1]) + "1"
    q = Queue(eight(payload), weave(padded))
    for _ in range(2):
        q.run(len(q.cells))
    if q.clock % 8 != 4 or q.bits != weave(letters):
        raise AssertionError("wrong phase-four launch")
    return q


def weight(payload, letters):
    return len(letters) + (len(payload) - 1) * letters.count("1")


def shift(old, new, k):
    """The necessary raw high-pop constraints, independent of phase."""
    keep = old[k:]
    return abs(len(old) - len(new)) <= k and new[:len(keep)] == keep


def ledger(payload, letters, formats):
    """Minimal cumulative costs obeying the same-format restrictions.

    letters excludes the first letter already written. The formats give
    one abstract label at each of the len(letters)+1 remaining boundaries.
    These inequalities alone do not guarantee a valid recording.
    """
    if not payload or len(formats) != len(letters) + 1:
        raise ValueError("supply one label at each boundary and a nonempty payload")
    values = [0]
    for b in letters:
        values.append(values[-1] + (len(payload) if b == "1" else 1))
    paid = [0]
    for j in range(1, len(formats)):
        cost = paid[-1]
        for i in range(j):
            if formats[i] == formats[j] and values[j] - values[i] > 2 * (j - i):
                cost = max(cost, paid[i] + len(letters) - j + 1)
        paid.append(cost)
    return paid


def main():
    payload = "1010"
    for n in (8, 16, 32, 64):
        q = phase_four(payload, "1" * (n + 1))
        q.run(8)
        print(f"{n} remaining letters and marker {q.bits[8*n:8*n+8]}")
        for count in (1, 2, 4):
            formats = [i % count for i in range(n + 1)]
            print(f"  {count} cyclic labels need ≥ {ledger(payload, '1' * n, formats)[-1]} high pops")


if __name__ == "__main__":
    main()
