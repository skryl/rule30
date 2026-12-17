"""Rediscover the joint zero/borrow taps and emit the packed proof steps."""
from itertools import product

from research.general.recurrent_program.recurrent_program import CODE, _ground
from research.general.packets.relay import evolve, loss
from research.two_feedback.overview.two_feedback import PACKETS, MASK


def path(word, width, ticks):
    """Maximize the retained prefix with certified one- or three-tick steps."""
    rows, widths, costs = [word], [width], [0]
    for t in range(1, ticks+1):
        rows.append(evolve(rows[-1], 1))
        w, k = widths[-1]-2, 1
        if t >= 3:
            before = widths[t-3]
            bound = before-loss((rows[t-3] >> (before-6)) & 63)
            if bound >= w:
                w, k = bound, 3
        widths.append(w)
        costs.append(k)
    choice = []
    while ticks:
        choice.append(str(costs[ticks]))
        ticks -= costs[ticks]
    return rows, widths, "".join(reversed(choice))


def windows(z, b, end):
    cmd = CODE["10" if z else "01"]
    rows, widths, first = path(cmd | (PACKETS[b] << 19), 121, 13)
    assert first == "13333"
    w = (rows[-1] << 741) | int(_ground(741), 2)
    return path(w, 741+widths[-1], end-13)


def search(end=98):
    """Search a common tick for the zero flag, live input and residual bit.

    Filter the Boolean truth tables first. Then require that a one-bit
    change reverses the complete packet on each of the four inputs,
    with every site outside the justified prefix left arbitrary.
    """
    cases = list(product((0, 1), repeat=2))
    states = {key: windows(*key, end) for key in cases}
    for t in range(13, end+1):
        i = t-13
        bound = min(s[1][i] for s in states.values())
        for j in range(max(0, bound-200), bound-8):
            if any((states[z, b][0][i] >> j) & 0x111 !=
                   (z & (1-b)) | (b << 4) | (((1-z) & b) << 8)
                   for z, b in cases):
                continue
            plans = []
            for z, b, edit in product((0, 1), repeat=3):
                vals, sizes, _ = states[z, b]
                tail, retained, plan = path(vals[i] ^ (edit << j), sizes[i], 520-t)
                if retained[-1] < 102 or tail[-1] & MASK != PACKETS[b ^ z ^ edit]:
                    break
                plans.append((z, b, edit, sizes[i], plan))
            else:
                yield t, j+t-760, plans


if __name__ == "__main__":
    for tick, site, plans in search():
        print(f"flag at tick {tick}, site {site}, residual at {site+8}")
        for z, b in product((0, 1), repeat=2):
            print("middle", z, b, windows(z, b, tick)[2])
        for plan in plans:
            print("finish", *plan)
