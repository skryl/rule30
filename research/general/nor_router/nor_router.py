"""Two-address NOR router on Rule 30's single-site seed.

Run 'python -m research nor_router' for both actual choices. Use '--replace 010'
to change only a command pair and selector at the first indicated visit.
The three digits denote x, y and s. All other visits follow the CA.
"""

from argparse import ArgumentParser
from dataclasses import dataclass


def advance(x):
    """The complete nonnegative left-moving row, least site first."""
    return (x << 2) ^ ((x << 1) | x)


def site(x, t, j):
    """Raw right-moving address j at tick t, physically at j+t."""
    return x >> (j + 2 * t) & 1


def gate(x, t, j):
    """Return a NOR input pair and output after checking its marker."""
    if site(x, t, j - 1) != 1:
        raise ValueError("missing NOR marker")
    c, a = site(x, t, j), site(x, t, j + 1)
    out = site(advance(x), t + 1, j - 1)
    if out != int(not (c or a)):
        raise AssertionError("wrong NOR output")
    return c, a, out


def install(x, t, j, bit):
    return x ^ ((site(x, t, j) ^ bit) << (j + 2 * t))


def address(i):
    """Visit tick, left command address and right command address."""
    if i < 0:
        raise ValueError("negative visit")
    r, b = divmod(i, 2)
    t = 2144 + 896 * r + 34 * b
    j = -2700 - 1792 * r - 656 * b
    return t, j, j + 7


@dataclass(frozen=True)
class Visit:
    index: int
    tick: int
    low: int
    high: int
    selector_inputs: tuple
    raw: tuple
    used: tuple
    updated: tuple
    answers: tuple


def visits(n, replacements=None):
    """Simulate one history with optional edits indexed by visit number."""
    if n < 0:
        raise ValueError("negative count")
    if replacements is None:
        replacements = {}
    x, t = 1, 0
    for i in range(n):
        u, j, k = address(i)
        while t < u - 1:
            x, t = advance(x), t + 1
        a, b, result = gate(x, t, j + 11)
        x, t = advance(x), t + 1
        raw = tuple(site(x, t, p) for p in (j, k, j + 10))
        if raw != (1, 1, i % 2) or raw[2] != result:
            raise AssertionError("router did not recover")
        if i in replacements:
            choice = tuple(map(int, replacements[i]))
            if len(choice) != 3 or any(bit not in (0, 1) for bit in choice):
                raise ValueError("expected three bits x, y, s")
            for pos, bit in zip((j, k, j + 10), choice):
                x = install(x, t, pos, bit)
        used = tuple(site(x, t, p) for p in (j, k, j + 10))
        while t < u + 5:
            x, t = advance(x), t + 1
        right, arg, right_out = gate(x, t, k)
        while t < u + 7:
            x, t = advance(x), t + 1
        left, data, left_out = gate(x, t, j)
        old_left, old_right, s = used
        if arg or data or left != (old_left ^ (1 - s)) or right != (old_right ^ s):
            raise AssertionError("routing failed")
        yield Visit(i, u, j, k, (a, b), raw, used, (left, right), (left_out, right_out))


def reset_checks():
    """Verify the 1607-cell return for all 16 phase and input triples."""
    mask = (1 << 1607) - 1
    state, initial = 1, {}
    for t in range(2178):
        if t in (2143, 2177):
            initial[t] = state
        state = advance(state) & mask
    for phase in (0, 1):
        u, j, k = address(phase)
        other = address(1 - phase)[0] - 1
        for bits in range(8):
            state = advance(initial[u - 1]) & mask
            for d, pos in enumerate((j, k, j + 10)):
                state = install(state, u, pos, bits >> d & 1)
            for _ in range(address(phase + 1)[0] - u - 1):
                state = advance(state) & mask
            if state != initial[other]:
                raise AssertionError((phase, bits))
    return True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--visit", type=int, default=0)
    parser.add_argument("--replace", choices=[f"{i:03b}" for i in range(8)])
    args = parser.parse_args()
    if args.count < 1 or args.replace is not None and not 0 <= args.visit < args.count:
        parser.error("count must be positive and include the requested replacement")
    changes = {args.visit: args.replace} if args.replace is not None else {}
    for v in visits(args.count, changes):
        a, b = v.selector_inputs
        x, y, s = v.used
        low, high = v.updated
        lo, hi = v.answers
        print(f"Visit {v.index} at tick {v.tick}. NOR({a},{b}) writes {v.raw[2]} "
              f"at {v.low + 10}.")
        if v.index in changes:
            print(f"  Diagnostic copy uses x={x}, y={y}, s={s}.")
        print(f"  At {v.tick+5} address {v.high} reads {high}, then writes {hi}.")
        print(f"  At {v.tick+7} address {v.low} reads {low}, then writes {lo}.")
    reset_checks()
    print("All 16 tests restore the next 1607-cell section.")


if __name__ == "__main__":
    main()
