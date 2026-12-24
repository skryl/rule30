"""Load a comparison or a deep literal into a chosen rank of an unbounded clock."""

from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_deep as deep
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


bridge = deep.bridge
order = bridge.order
BACKGROUND = 0xc5b27e
WEST = "".join(str(BACKGROUND >> (-j % 28) & 1) for j in range(28))


@lru_cache(maxsize=4)
def periodic(t):
    x = BACKGROUND
    for _ in range(t):
        y = x | x << 28
        x = (((y << 2) ^ (y | y << 1)) >> 28) & ((1 << 28)-1)
    return x


def reference(width, steps):
    """Packed western clock from a defect at ray one. The low bit is ray one."""
    x = 0
    mask = (1 << width)-1
    for t in range(steps+1):
        yield x
        bg = periodic(t % 4)
        y = x << 2 | (bg >> 27) | ((bg & 1) << 1)
        x = (y ^ ((y >> 1) | (y >> 2))) & mask


@lru_cache(maxsize=8)
def locate(i, width=128):
    """Bounded replay search. The mathematical bound can be much larger."""
    p = 4 << i
    values = list(reference(width, (width+1)*p))
    for j in range(1, width+1):
        if ((values[j*p] ^ values[(j+1)*p]) >> (j-1)) & 1:
            return j
    raise ValueError("rank exceeds the replay search width")


def schedule(t, low, width):
    n = len(low)
    j = locate(n, width)
    base = t+4*(j-1)*(4 << n)
    v = list(reference(j, base+(4 << n)))
    k = 0
    for i, bit in enumerate(low):
        if bit not in (0, 1):
            raise ValueError("expected a binary lower word")
        if (v[base+4*k] >> (locate(i, width)-1)) & 1 != bit:
            k += 1 << i
    return j, base+4*k, v[base+4*k]


@lru_cache(maxsize=16)
def prepare(pairs, low, width):
    t = len(pairs)
    j, phase, ref = schedule(t, low, width)
    delta = 2*t-(j-1)
    # In increasing index order the final prepared western carrier ends
    # at ray j-1. The joining inverse takes those sites in reverse order.
    length = 28*t-delta
    bg = periodic(phase % 4)
    end = "".join(str((ref >> (i-1) if i > 0 else bg >> (i % 28)) & 1)
                  for i in range(j-1, j-length-57, -1))
    start = bridge.inverse(pairs, end)
    if start[length:] != WEST*2:
        raise AssertionError(("unexpected carrier phase", start[length:]))
    return start[:length][::-1], j, phase, delta


def attach(source, gap, pairs, low, width):
    tape, j, phase, delta = prepare(pairs, tuple(low), width)
    east = "".join(str(source[i-gap]) for i in range(1, gap+source.start+len(source.data)))
    row = Row(tape+east, 1-28*len(pairs), left=WEST)
    return row, j, phase, delta


def direct(bit, low=(), separation=0, width=128):
    source = deep.high.layout((1, 1, 1, 0, bit))
    pairs = deep.history(separation)
    gap = 448*separation+58
    row, j, phase, delta = attach(source, gap, pairs, low, width)
    return row, len(pairs), j, phase, gap+113-delta


def comparison(a, b, low=(), separation=0, width=128, backend="auto"):
    cs = (order.compare(a, b),)
    source = bridge.latch.layout(cs, 0, 0, backend)
    t, pos = bridge.Station(cs, 0).port
    end, gap, loops = bridge.link(t, pos, separation)
    pairs = tuple(bridge.history(t, gap, loops))
    row, j, phase, delta = attach(source, gap, pairs, low, width)
    return row, end, j, phase, (t, gap+pos+1-t-delta)


def verify(case, value, low=(), length=33, backend="auto"):
    row, t, j, phase, initial = case
    if isinstance(initial, int):
        where = 0, initial, 1
    else:
        start, site = initial
        where = start, site, 1
    windows = [(t+u, 1-t-u, j+3) for u in range(length)]
    engine, data = sample(row, [where]+windows, backend)
    if data[0] != str(value):
        raise AssertionError(("source", where, data[0]))
    frames = data[1:]
    bits = "".join(x[j-1] for x in frames)
    control = "".join(x[j-3] for x in frames)
    if tuple(int(frames[0][locate(i)-1]) for i in range(len(low))) != tuple(low):
        raise AssertionError("wrong lower word")
    reference_words = list(reference(j, phase+length))
    sign = value ^ (reference_words[phase] >> (j-1))
    p = 4 << len(low)
    for u, f in enumerate(frames):
        if f[:j-1] != f"{reference_words[phase+u]:0{j}b}"[::-1][:j-1]:
            raise AssertionError(("reference", u))
        if int(f[j-1]) != sign ^ (reference_words[phase+u] >> (j-1)):
            raise AssertionError(("tap", u))
        if f[j-2] != "0" or f[j] != "1":
            raise AssertionError(("guard", u))
        if u >= p and bits[u] == bits[u-p]:
            raise AssertionError(("missing complement", u))
        if u+1 < length:
            if int(bits[u+1]) != int(bits[u]) ^ int(control[u]):
                raise AssertionError(("write", u))
            if frames[u+1][j+1] == bits[u]:
                raise AssertionError(("lost relay", u))
        if u+2 < length:
            if int(frames[u+2][j+2]) != int(bits[u]) & (1-int(frames[u+1][j+2])):
                raise AssertionError(("selection", u))
    return engine, bits, control


def visit(case, backend="auto"):
    row, t, j, _, _ = case
    if j != 30:
        raise ValueError("the memory-to-memory check starts at rank zero")
    s = 4*t + (118-1)*8
    windows = [(s+i, 1-s-i, 118) for i in range(136)]
    engine, frames = sample(row, windows, backend)
    for i in range(118):
        if frames[i][115] == frames[i+4][115]:
            continue
        states = []
        for k in (i, i+4, i+8, i+12):
            f = frames[k]
            x, op, guard, old = map(int, (f[29], f[115], f[116], f[117]))
            new = int(frames[k+1][117])
            if f[:29] != frames[i][:29] or guard != 0 or new != old ^ op:
                raise AssertionError(("higher write", k))
            states.append((x, old, new))
        if len({(x, r) for x, r, _ in states}) != 4:
            raise AssertionError("missing an input combination")
        if len({x ^ r ^ y for x, r, y in states}) != 1:
            raise AssertionError("inconsistent polarity")
        return engine, s+i, tuple(states)
    raise AssertionError("no selected visit")


if __name__ == "__main__":
    for a, b in ((2, 1), (1, 2)):
        case = comparison(a, b)
        name, bits, updates = verify(case, int(a <= b))
        _, u, examples = visit(case)
        print(f"{name} {a}<={b} time {case[1]} at ray {case[2]}: {bits[:16]}, "
              f"updates {updates[:16]}, later visits from {u}: {examples}")
    for low in ((0,), (1,)):
        for bit in (0, 1):
            case = direct(bit, low)
            name, bits, updates = verify(case, bit, low)
            print(f"{name} lower {low[0]} pin {bit} at site {case[4]} "
                  f"time {case[1]} at ray {case[2]}: {bits[:16]}, updates {updates[:16]}")
