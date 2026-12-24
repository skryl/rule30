"""Find and replay the first two links of the adjacent-rank program."""

from dataclasses import dataclass
from functools import lru_cache, reduce
from operator import xor

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan as fan


SITES = (29, 400, 87867)
RETURN = (128, 768, 176896)


def deck(w):
    if w < 0:
        raise ValueError("a finite nonnegative phase word is required")
    mask = 0x2473
    for _ in range(4*w):
        mask = (mask << 2) ^ (mask | (mask << 1))
    return fan.bank.Row(f"{mask:b}"[::-1])


def span(n):
    return 4 << n


def stable(n):
    return (SITES[n]-1)*span(n)+2*span(n)+3


@lru_cache(maxsize=None)
def clock(n, backend="auto"):
    """Confirm the prefix return and read one period on the reference orbit."""
    t, j, p = RETURN[n], SITES[n], 2*span(n)
    windows = [(t, -t, j+4)]
    windows += [(u, j-3-u, 7) for u in range(t, t+p)]
    windows += [(t+p, -t-p, j+4)]
    _, data = fan.bank.sample(deck(0), windows, backend)
    if data[0] != data[-1]:
        raise AssertionError(("prefix return", n))
    frames = [tuple(map(int, s)) for s in data[1:-1]]
    for i, (copy, pulse, guard, state, high, wire, old) in enumerate(frames):
        if copy != pulse or guard or not high:
            raise AssertionError(("guard", n, i))
        if frames[(i+p//2) % p][3] == state:
            raise AssertionError("missing complement")
        if frames[(i+1) % p][3] != state ^ pulse or frames[(i+1) % p][5] != 1-state:
            raise AssertionError("tap or wire")
        if frames[(i+1) % p][6] != (1-wire) & (1-old):
            raise AssertionError("latch")

    def read(u, w=0):
        if u < t:
            raise ValueError("before certified repeat")
        return frames[(u-t+4*w) % p]

    return read


@dataclass(frozen=True)
class Stage:
    rank: int
    fresh: int
    match: int
    leave: int
    arrive: int


def plan(n, after=0, *, backend="auto"):
    left = clock(n, backend)
    right = clock(n+1, backend)

    def parity(read, cells, tick, pos):
        return reduce(xor, (read(tick, w)[pos] for w in range(cells)))

    def full(t):
        return parity(left, 1 << n, t, 3)

    delay = (SITES[n+1]-SITES[n]-2)//2
    first = max(after, stable(n+1))+4
    s = next(u for u in range(first, first+8)
             if full(u) and parity(right, 2 << n, u+delay, 1))
    b = max(t for t in range(s-4, s) if not full(t))
    u = s+4*parity(right, 2 << n, s+delay, 3)
    v = u+delay
    if not sensitive(n, v, backend=backend):
        b, s, u, v = (t+span(n) for t in (b, s, u, v))
        if not sensitive(n, v, backend=backend):
            raise AssertionError("alignment")
    if not parity(left, 1 << n, b, 1) or not full(b+1):
        raise AssertionError("fresh sender")
    if parity(right, 2 << n, v, 3) or not parity(right, 2 << n, v+1, 3):
        raise AssertionError("receiver parity")
    return Stage(n, b, s, u, v)


def sensitive(n, v, *, backend="auto"):
    """Equal old receiver, opposite pulse when changing one phase bit."""
    right = clock(n+1, backend)
    return tuple(w for w in range(1 << n)
                 if right(v, w)[3] == right(v, w+(1 << n))[3] and
                 right(v, w)[1] != right(v, w+(1 << n))[1])


def schedules(*, backend="auto"):
    first = plan(0, backend=backend)
    return first, plan(1, first.arrive+5, backend=backend)


def compile_word(lower, commands, stages, *, backend="auto"):
    if lower not in (0, 1) or len(commands) > len(stages):
        raise ValueError("one low bit and a command per stage")
    w = lower
    for step, mode in zip(stages, commands):
        if mode not in (0, 1):
            raise ValueError("clear or invert")
        if clock(step.rank+1, backend)(step.arrive+1, w)[3] != mode:
            w += 2 << step.rank
    return w


def run(stage, w, *, backend="auto"):
    """Check the first update, the entire path and both following latch steps."""
    n = stage.rank
    i, j = SITES[n:n+2]
    left, right = clock(n, backend), clock(n+1, backend)
    # The prefix through j+3 repeats for each encoded row by this date.
    p = 2*span(n+1)
    shift = ((stage.fresh-RETURN[n+1])//p)*p
    b, u, v = stage.fresh-shift, stage.leave-shift, stage.arrive-shift
    start = [(t, i-3-t, 7) for t in range(b, u+1)]
    path = [(u+d, i-u+d, 4) for d in range(v-u+1)]
    finish = [(t, j-3-t, 7) for t in range(v, v+5)]
    name, data = fan.bank.sample(deck(w), start+path+finish, backend)
    frames = [tuple(map(int, text)) for text in data]
    if frames[:len(start)] != [left(t, w) for t in range(b, u+1)]:
        raise AssertionError("sender")
    if frames[-5:] != [right(t, w) for t in range(v, v+5)]:
        raise AssertionError("receiver")
    z = left(u, w)[3]
    mask = 0
    for first, second, third, _ in frames[len(start):-6]:
        if first != z:
            raise AssertionError("path")
        mask ^= second | third
        z ^= second | third
    if z != frames[-6][0] or z != frames[-5][1]:
        raise AssertionError("equal control copy")
    mode = frames[-4][3]
    old, new = frames[-3][6], frames[-2][6]
    if new != mode & (1-old) or frames[-1][6] != frames[-3][3] & (1-new):
        raise AssertionError("next two operations")
    return name, (mode, old, new, mask)


if __name__ == "__main__":
    links = schedules()
    print(*links, sep="\n", flush=True)
    results = {}
    for word in range(8):
        recorded = [run(stage, word) for stage in links]
        commands = [values[0] for _, values in recorded]
        if compile_word(word & 1, commands, links) != word:
            raise AssertionError("program")
        results[word] = tuple(v for _, v in recorded)
        print(word, *recorded, flush=True)
    for stage in links:
        n, v = stage.rank, stage.arrive
        for r in sensitive(n, v):
            e = clock(n+1)(v, r)[3]
            for h in range(1 << (1-n)):
                w = r+(e << (n+1))+(h << (n+2))
                z = w+(1 << n)
                first, second = results[w][n], results[z][n]
                if (first[1] or second[1] or first[2] != 1-second[2] or
                        first[3] != second[3]):
                    raise AssertionError(("branch", n, w, z))
                if n and results[w][n-1][0] == results[z][n-1][0]:
                    raise AssertionError("previous mode")
                print("common prior zero", n, w, z, flush=True)
