"""One stationary vertical word after a Canal packet passes."""
from research.canal.climb.canal_climb import medium
from research.coupler.climb.coupler_climb import stage, successor
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import PACKET

SITE = -30
LENGTH = 116
MARKER = 0xC1FBF13C39482254520A905482A41


def monitor(bits):
    """Return the ending tick of the first matching word, testing every tick."""
    value = 0
    for tick, digit in enumerate(bits):
        value = (value >> 1) | (int(digit) << (LENGTH-1))
        if tick+1 >= LENGTH and value == MARKER:
            return tick
    return None


def replay(row, through, backend="auto", *, flip=None):
    """Finite validation only. An optional flip acts on a diagnostic copy."""
    mode, values = sample(row, [(t, SITE, 1) for t in range(through+1)], backend, flip=flip)
    return mode, monitor(values)


def stages():
    # Use the second station west throughout the first 135 ticks.
    block = 98, {medium(82, 0) | PACKET << 82}
    yield block
    for t in range(134):
        block = successor(t, block)
        yield block


def sequence():
    result = []
    for width, words in stages():
        bits = {v >> 51 & 1 for v in words}
        if width <= 51 or len(bits) != 1:
            raise AssertionError("ambiguous reading")
        result.append(str(bits.pop()))
    return "".join(result)


def emit():
    first, *tail = stages()
    bits = sequence()
    print(f"def readings : Nat := {int(bits[::-1], 2):#x}")
    print(f"def marker : Nat := {int(bits[19:][::-1], 2):#x}")
    print("def entry : Stage := " + stage(first))
    print("def flight : List Stage :=\n  [" + ",\n   ".join(map(stage, tail)) + "]")


if __name__ == "__main__":
    emit()
