"""Check the two counter programs and the recurring zero-controlled work cell.

Use the physical Rule 30 light cones. No intermediate row or boundary
history is supplied to the simulator.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


WIND = "00010110110000101101"
HEADERS = (2204233, 6562241)
MARK = (0x7AC0E953, 0xC0E3F3D0)
WORK = (0x36F39ACF006FAC53, 0x728AB7A23062F54A)
HIGH = (0x67484F70E86C161BC72A679A480E3EF1, 0x9ED4A150F46EEAC25C98DDA23622963)
COMMAND = 12288
BASE = 37


def row(back, payload):
    if back not in (0, 1) or payload < 0:
        raise ValueError("use one program bit and an unsigned payload")
    word = 15981 | HEADERS[back] << 14 | payload << BASE
    width = BASE + max(8, payload.bit_length())
    return Row(f"{word:0{width}b}", 1-width, right=WIND)


def unpack(word):
    """Return selector, left counter, right counter, marker and work bit."""
    return (word & 1, word >> 2 & 3, (word >> 1 & 1) | (word >> 3 & 2),
            word >> 5 & 1, word >> 6 & 1)


def command(back, word):
    selector, left, right, marker, work = unpack(word)
    step = -1 if back else 1
    if selector ^ back:
        right = (right+step) % 4
    else:
        left = (left+step) % 4
    marker ^= MARK[back] >> (word & 31) & 1
    work ^= WORK[back] >> (word & 63) & 1
    return selector ^ (not back), left, right, marker, work


def observations(back, payload, commands, backend, *, width=8, gates=False):
    """The leftmost sampled ray is the first bit of each returned string."""
    if commands < 1 or width < 8 or (gates and width < 10):
        raise ValueError("need a positive command count and eight payload rays")
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for the full light cones")
    windows = []
    for j in range(commands+1):
        t = COMMAND*j
        windows.append((t, t-(BASE+width-1), BASE+width))
        if gates and j % 4 == 2:
            windows.extend((t+d, t+d-(BASE+9), 4) for d in (1, 2, 3, 4, 26))
    engine, words = sample(row(back, payload), windows, backend)
    images = iter(int(w, 2) for w in words)
    states, writes = [], {}
    for j in range(commands+1):
        body, header = divmod(next(images), 1 << BASE)
        if header != 15981 | HEADERS[back] << 14:
            raise AssertionError(("header", back, payload, j, header))
        if j and unpack(body) != command(back, states[-1]):
            raise AssertionError(("command", back, payload, j, states[-1], body))
        if j:
            toggle = HIGH[back] >> (states[-1] & 127) & 1
            if (body ^ states[-1]) >> 7 & 1 != toggle:
                raise AssertionError(("higher digit", back, payload, j))
        states.append(body)
        if gates and j % 4 == 2:
            writes[j] = tuple(next(images) for _ in range(5))
    return engine, states, writes


def exhaustive(backend="auto"):
    """Each case runs on a new full row, with additional payload to the west."""
    for back, bits in product(range(2), range(256)):
        payload = bits | (bits+1+back)**2 << 8
        engine, _, _ = observations(back, payload, 1, backend)
    return engine, 512


def _signed(states, writes, j, direction):
    """Two actual higher digits count up or down with a raw sign input."""
    x = states[j]
    f, g, y = (x >> i & 1 for i in (7, 8, 9))
    _, second, third, fourth, handed = writes[j]
    f2, g2, y2 = (second >> i & 1 for i in (1, 2, 3))
    if g != f ^ direction or (f2, g2, y2) != (1-f, 1-direction, y):
        raise AssertionError(("generated controls", j, x, second))
    if third >> 2 & 1 != g2 ^ f2 or fourth >> 3 != y2 ^ (f2 == g2):
        raise AssertionError(("higher product", j, x, writes[j]))
    a, b = handed >> 1 & 1, handed >> 3
    if a != f2 or b != 1-(fourth >> 3) or a+2*b != (f+2*y+1-2*direction) % 4:
        raise AssertionError(("signed step", j, x, writes[j]))
    if j+16 < len(states) and states[j+16] >> 6 & 10 != handed & 10:
        raise AssertionError(("later handoff", j, handed, states[j+16]))


def replay(work, width=1, backend="auto", *, direction=0):
    """Read one block of 16*2**width commands from a single initial row."""
    if work not in (0, 1) or direction not in (0, 1) or width < 0:
        raise ValueError("use work and direction bits and a nonnegative high-word width")
    count = 16 << width
    payload = 19 | work << 6 | direction << 8
    engine, states, writes = observations(0, payload, count, backend, width=64, gates=True)
    slots = []
    for i in range(width):
        delta = states[0] ^ states[16 << i]
        r = (delta & -delta).bit_length()-1
        if r <= (slots[-1] if slots else 6):
            raise AssertionError(("need strictly increasing taps within 64 rays", i, r))
        slots.append(r)
    if width and slots[0] != 7:
        raise AssertionError(("first higher digit", slots))
    pairs = set()
    for j in range(0, count, 4):
        selector, left, right, _, _ = unpack(states[j])
        _, _, generated, marker, _ = unpack(states[j+1])
        _, _, held, new, old = unpack(states[j+2])
        hit = int(generated == 0)
        if (selector != 1 or left % 2 or (right+1) % 4 != generated or
                generated != held or old != work or new != (marker ^ hit)):
            raise AssertionError(("counter read", j))
        expected = work ^ (1-(hit & marker)), work ^ marker
        first, second, third, _, _ = writes[j+2]
        if (first & 1, second & 1) != expected:
            raise AssertionError(("work cell", j, writes[j+2], expected))
        digit = states[j+2] >> 7 & 1
        if second >> 1 & 1 != digit ^ ((not hit) and marker == work):
            raise AssertionError(("higher write", j, writes[j+2], digit))
        use = (second >> 1 & 1) if marker == work else 1
        if (third ^ second) >> 2 & 1 != use:
            raise AssertionError(("consumption", j, writes[j+2]))
        if work == 0 and j % 16 == 12:
            _signed(states, writes, j+2, direction)
        high = sum((states[j+2] >> r & 1) << i for i, r in enumerate(slots))
        pairs.add((hit, marker, high))
    if pairs != set(product(range(2), range(2), range(1 << width))):
        raise AssertionError(("missing combinations", slots, pairs))
    return engine, tuple(slots), len(pairs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="replay both headers on all inputs")
    parser.add_argument("--width", type=int, default=1, help="high-word width for the long run")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.all:
        print(*exhaustive(args.backend), "header/input pairs", flush=True)
    for bit, sign in ((0, 0), (0, 1), (1, 0)):
        name, sites, cases = replay(bit, args.width, args.backend, direction=sign)
        print(name, "work", bit, "direction", sign, "taps", sites,
              "control/word combinations", cases, flush=True)
