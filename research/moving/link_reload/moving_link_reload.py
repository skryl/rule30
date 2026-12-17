"""A necessary earlier clock reading for the two-control relay."""
from research.moving.link_handoff.moving_link_handoff import WEST
from research.moving.link_relay.moving_link_relay import BASE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def rewind(word, pair):
    """All predecessor cells of a finite window for a chosen east pair."""
    bits = [pair >> 1, pair & 1]
    for bit in reversed(word):
        bits.append(int(bit) ^ (bits[-1] | bits[-2]))
    return "".join(map(str, reversed(bits)))


def certificate(word, ticks):
    """Back up at a fixed site, forgetting unconstrained eastern bits."""
    widths = []
    for t in range(ticks):
        choices = [rewind(word, j) for j in range(4)]
        n = next(i for i, bits in enumerate(zip(*choices)) if len(set(bits)) > 1)
        if not n:
            raise AssertionError(("no common low bit", t))
        if t+1 == ticks:
            return widths, int(choices[0][0])
        word = choices[0][1:n]
        widths.append(len(word))


def target(early, here):
    """Increasing site order starting at the cell east of the clock."""
    panel = f"{BASE | int(early) << 27:b}"[::-1][:53]
    return panel if here else WEST[:41][::-1]+panel


def replay(early, here, pair=0, backend="auto"):
    """Construct finite preimages and follow an independent forward orbit."""
    ticks = (4 if early else 7) if here else (10 if early else 12)
    shift = 0 if here else 41
    panel = target(early, here)
    width = 38 if early and here else len(panel)
    widths, prior = certificate(panel[:width], ticks)
    final = WEST[shift:shift+22][::-1]+panel
    before = final
    for t in range(ticks):
        before = rewind(before, (pair+t) % 4)
    row = Row(before, -21-ticks)
    mode, (old, window, new) = sample(row, [(0, 0, 1), (ticks, -21, len(final)),
                                           (13, 0, 1)], backend)
    if window != final or int(old) != prior or old == new:
        raise AssertionError((ticks, prior, old, window, new))
    return mode, ticks, widths, old+new


if __name__ == "__main__":
    for at_sender in (False, True):
        for pin in (False, True):
            print(at_sender, pin, *replay(pin, at_sender))
