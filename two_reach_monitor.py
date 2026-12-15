"""Finite advice search and moving windows of the Rule 30 packet clock."""

from itertools import count

# The two words encoding old state 2 differ at bit 10.
WIDE = (1102, 1262, 1050, 562, 1970, 26)
MOVES = ((3, 4, 0, 1, 2, 0), (0, 1, 4, 3, 5, 4))
BLOCK = (0x892959c838e10e, 0x1892959c838e10e)


def answer(signal, key, examples, x):
    """Return (decision, elapsed ticks) for a certified negative basis.

    A key is None off-interface. Equal nonempty keys must agree on
    future acceptance. Every negative trajectory must eventually meet
    a basis element. These preconditions are needed for termination.
    """
    for t in count():
        if signal(x, t):
            return True, t
        code = key(x, t)
        if code is not None and any(key(y, t) == code for y in examples):
            return False, t


def slot(bit, packet, right=0, width=11):
    """All 39 physical ticks of a slot and its next register boundary.

    Returns a moving nine-cell prefix for wide packets or six cells for
    ordinary packets, and the following register of the selected width.
    The input right exterior can be set independently.
    """
    if (bit not in (0, 1) or width not in (8, 11) or right < 0
            or not 0 <= packet < 1 << width):
        raise ValueError("invalid slot")
    z = BLOCK[bit] | (packet << 57) | (right << (57+width))
    windows = []
    for j in range(39):
        i = 57-j-6*j//13
        windows.append((z >> i) & ((1 << (width-2))-1))
        z ^= (z >> 1) | (z >> 2)
    return tuple(windows), z & ((1 << width)-1)
