"""Two adjacent command cells on a Climb with two cycles still pending."""
from research.canal.climb.canal_climb import mount
from research.coupler.climb.coupler_climb import stage, successor
from research.coupler.interrupt.coupler_interrupt_compare import branch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


def cancelled():
    """Both natural bits change. The whole next 216-cell prefix is known."""
    values = set()
    for v in list(branch())[-1][1]:
        x = v ^ (3 << 104)
        for t in range(16):
            x = (x << 1 | (0x13D6 >> (t % 13) & 1)) ^ (x | x >> 1)
        values.add(x % (1 << 122))
    assert len(values) == 1
    next_word = 0xF09A96D988BC335FEC5294E3CFE56F7B9A381E908475A6117CE74A
    return (next_word >> 122 << 122) | values.pop()


def emit():
    block = 175, {cancelled() >> 41}
    print("def reversedStart : Stage := " + stage(block))
    tail = []
    for t in range(2, 371):
        block = successor(t, block)
        tail.append(stage(block))
    print("def reversedPath : List Stage :=\n  [" + ",\n   ".join(tail) + "]")


def replay(n, east, bits, backend="auto"):
    if n < 2 or bits not in ("00", "01", "10", "11"):
        raise ValueError("expected at least two cycles and two input bits")
    source = mount(n, east)
    assert source.data[104:106] == "01"
    data = source.data[:104] + bits + source.data[106:]
    row = Row(data, 1, source.left, source.right)
    delay = {"00": 336, "11": 323}.get(bits)
    queries = [(t, 0, 2) for t in range(804)] + [(16, 1, 216)]
    if delay:
        queries.append((delay, 1, 16))
    mode, values = sample(row, sorted(queries), backend)
    result = dict(zip(sorted(queries), values))
    hit = next((t for t in range(804) if result[t, 0, 2] == "01"), None)
    if hit != delay:
        raise AssertionError("unexpected first report")
    if delay and int(result[delay, 1, 16][::-1], 2) != PACKET:
        raise AssertionError("noncanonical packet")
    if bits == "10" and int(result[16, 1, 216][::-1], 2) != cancelled():
        raise AssertionError("unexpected cancellation")
    return mode, hit


if __name__ == "__main__":
    emit()
