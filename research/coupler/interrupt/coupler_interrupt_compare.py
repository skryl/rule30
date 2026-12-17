"""Transparent comparison at the natural Climb continuation."""
from argparse import ArgumentParser

from research.canal.climb.canal_climb import mount
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET
from research.coupler.climb.coupler_climb import compress, stage, successor
from research.coupler.interrupt.coupler_interrupt import pull
from research.coupler.interrupt.coupler_interrupt_two import ancestors, rising
from research.coupler.causal.coupler_projection import advance


def branch():
    """Refine the last two reverse steps of the two-cycle projection."""
    width, words = list(ancestors())[-3]
    yield width, words
    for size in (157, 143):
        words = sorted({(pull(w, width, z) >> 1) % (1 << size)
                        for w in words for z in range(4)})
        width = size
        yield width, words


def emit_back():
    rows = list(branch())
    for i, (width, words) in enumerate(rows):
        hints = []
        if i < 2:
            m, successors = rows[i+1]
            for w in words:
                packed = 0
                for pair in range(4):
                    y = pull(w, width, pair)
                    j = successors.index((y >> 1) % (1 << m))
                    hint = j + ((y & 1) << 8) + ((y >> (m+1)) << 9)
                    assert j < 256 and hint < (1 << 32)
                    packed |= hint << (32*pair)
                hints.append(packed)
        data = "(catalog 30).words" if not i else (
            "[" + ",\n   ".join(map(hex, words)) + "]")
        print(f"def fork{i} : Band := ⟨{width},\n  " + data + ",\n  [" +
              ",\n   ".join(map(hex, hints)) + "]⟩\n")


def impulse():
    width, words = list(branch())[-1]
    words = {w ^ (1 << 121) for w in words}
    for t in range(4):
        words = advance(words, t, width)
    for t in range(4, 402):
        width, words = compress(width, words)
        yield width, words
        if t < 401:
            width, words = successor(t, (width, words))


def emit_flight():
    frames = list(impulse())
    common = list(rising())
    assert frames[163-4:] == common[85-2:]
    print("def compareStart : Stage := " + stage(frames[0]))
    print("def comparePath : List Stage :=\n  [" +
          ",\n   ".join(map(stage, frames[1:163-4])) + "] ++ raisedPath.drop 82\n")


def replay(n, k, east, control, backend="auto"):
    """Write constant control initially, or on a diagnostic copy at cycle k."""
    if not 0 <= k <= n-2 or control not in (0, 1):
        raise ValueError("expected two remaining cycles and a binary control")
    row = mount(n, east)
    b, t0 = 123*k, 16*k
    _, (bits,) = sample(row, [(t0, b+108, 15)], backend)
    if bits[0] == bits[-1]:
        raise AssertionError("comparison bits agree on an unedited row")
    signal = int(bits[0])
    flip = None
    if k == 0:
        data = list(row.data)
        data[122-row.start] = str(control)
        row = Row("".join(data), row.start, row.left, row.right)
    elif int(bits[-1]) != control:
        flip = (t0, b+122)
    date = 403*k+401
    queries = [(t, -7, 9) for t in range(date+403)] + [(date, 1, 16)]
    mode, result = sample(row, sorted(queries), backend, flip=flip)
    table = dict(zip(sorted(queries), result))
    windows = [table[q] for q in queries[:-1]]
    first = next((t for t, w in enumerate(windows) if w[-2:] == "01"), None)
    zero = "".join(w[7] for w in windows).find("000")
    west = "".join(w[0] for w in windows).find("00")
    if signal == control:
        packet = int(table[date, 1, 16][::-1], 2)
        if (first, zero, west, packet) != (date, date-1, date+13, PACKET):
            raise AssertionError("unexpected comparison alarm")
    elif (first, zero, west) != (None, -1, -1):
        raise AssertionError("unexpected report on transparent continuation")
    return mode, signal, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--flight", action="store_true")
    if parser.parse_args().flight:
        emit_flight()
    else:
        emit_back()
