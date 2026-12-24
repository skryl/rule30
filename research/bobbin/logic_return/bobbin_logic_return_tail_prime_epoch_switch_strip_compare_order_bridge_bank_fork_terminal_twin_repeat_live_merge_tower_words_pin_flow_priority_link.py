"""Four live writes and the three-stage decision from literal records."""

from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority as priority
from research.general.orbits.orbits import sample


def read(z, a, b, c, gap, before=(), after=(), old=0, suffix="", backend="auto"):
    if gap < 1:
        raise ValueError("the next record must be farther west")
    w = list(before)+[z, a, b]+[None]*(gap-1)+[c]+list(after)
    row = priority.initial(w, old, suffix)
    j = -8*len(before)
    t = 4*gap
    if gap == 1:
        last = f"{a^b^c}{1-b}{1-(a&b)}"
        op = 1-(a|b)
    elif gap == 2:
        last = f"{((1-a)&b)^c}{b}{(1-a)&b}"
        op = a&b
    else:
        last = f"{c}{b}0"
        op = b
    probes = [
        (1, j, str(1-z)),
        (5, j, str(int(z == a))),
        (9, j, str(int(a == b))),
        (t, j-18, f"{c}0{1-b}"),
        (t+1, j-16, str(int(b == c))),
        (t+4, j-10, f"{b^c}{1-b}1"),
        (t+5, j-8, str(int(b == c))),
        (t+8, j-2, last),
        (t+9, j, str(c^op)),
    ]
    probes.sort()
    windows = [(u, site-u, len(bits)) for u, site, bits in probes]
    name, values = sample(row, windows, backend)
    writes = []
    for (u, site, bits), actual in zip(probes, values, strict=True):
        if actual != bits:
            raise AssertionError(((z, a, b, c), gap, j, u, site, bits, actual))
        if site == j:
            writes.append((u, int(actual)))
    return name, writes


if __name__ == "__main__":
    for gap in range(1, 13):
        for p in product((0, 1), repeat=4):
            read(*p, gap, before=(0, None, 1), after=(0, 1), old=1, suffix="110001")
    print("192 short rows passed", flush=True)
    for z, a, b, c in product((0, 1), repeat=4):
        print((z, a, b, c), read(z, a, b, c, 8192, after=(1, 1)), flush=True)
