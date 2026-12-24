"""Check the physical region that transmits the three-input result."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_direct as direct


fan = direct.fan
WEST = fan.TARGET-1
WIDTH = 4255
SETTLED = fan.SETTLE+32*(WIDTH-1)
MASK = (1 << 32)-1


def wave():
    """Unique 32-tick temporal columns forced from the left."""
    columns = [0, 0x3F3CC0C3]
    while len(columns) < WIDTH:
        a, b = columns[-2:]
        if not b:
            raise AssertionError("passive guard inside the verified region")
        c = 0
        for _ in range(32):
            value = a ^ (b | c)
            c = ((value << 1) & MASK) | (value >> 31)
        if ((c >> 1) | ((c & 1) << 31)) != a ^ (b | c):
            raise AssertionError("temporal column")
        columns.append(c)
    return columns


def at(columns, t, j):
    return (columns[j] >> (t % 32)) & 1


def catalog(columns):
    """First offset of every truth word on the two types of physical path."""
    result = {}
    for first in (1, 2):
        for u in range(4):
            offsets = {}
            for d in range(2127):
                j = first+2*d
                word = sum(at(columns, u+d+4*i, j) << i for i in range(8))
                offsets.setdefault(word, d)
            if len(offsets) != 256:
                raise AssertionError(("truth words", first, u))
            result[first, u] = tuple(offsets[w] for w in range(256))
    return result


def short(columns):
    """Compare choices of the third bit at every local time residue."""
    for first in (1, 2):
        for t in range(32):
            d = 0 if first == 1 else (1 if t % 2 else 3)
            j = first+2*d
            if at(columns, t+d, j) == at(columns, t+d+16, j):
                raise AssertionError(("third bit lost", first, t))


def native(a, b, z, columns, *, backend="auto"):
    """One unmodified physical run through the certified strip."""
    phase = 4*a+8*(1-b)+16*z
    windows = [(t, WEST-t, WIDTH) for t in range(SETTLED, SETTLED+32)]
    if phase == 0:
        windows = [(SETTLED, -SETTLED, WEST+WIDTH)]+windows
        windows.append((SETTLED+32, -SETTLED-32, WEST+WIDTH))
    engine, raw = fan.bank.sample(direct.inputs(a, b, z), windows, backend)
    if phase == 0:
        if raw[0] != raw[-1]:
            raise AssertionError("full prefix return")
        raw = raw[1:-1]
    for t, data in enumerate(raw):
        if data != "".join(str(at(columns, phase+t, j)) for j in range(WIDTH)):
            raise AssertionError(("physical strip", phase, t))
    return engine


if __name__ == "__main__":
    data = wave()
    short(data)
    table = catalog(data)
    print("offsets", sum(map(len, table.values())), "latest", max(map(max, table.values())), flush=True)
    for bits in fan.fork.TRIPLES:
        name = native(*bits, data)
        print(name, bits, "all 32 frames verified", flush=True)
