"""Read ten specified bits at one fixed site west of the sender."""
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import CLOCK

SITE = -287
INDICES = (0, 1, 3, 6, 7, 8, 11)
WORD = "".join(str(CLOCK >> ((12+i) % 13) & 1) for i in range(637)) + "0"
SAMPLES = (637, *(350-i for i in INDICES), 13, 0)
MASK = sum(1 << j for j in SAMPLES)
WANT = int(WORD, 2) & MASK


def observe(bits, full=False):
    """Return the first match's end, keeping only the latest 638 bits."""
    history = 0
    width = (1 << len(WORD))-1
    mask, want = (width, int(WORD, 2)) if full else (MASK, WANT)
    for tick, digit in enumerate(bits):
        history = ((history << 1) & width) | int(digit)
        if tick+1 >= len(WORD) and history & mask == want:
            return tick
    return None


def replay(row, through=1024, backend="auto", *, flip=None, flips=()):
    """Finite comparison from the contact row, returning the backend name."""
    mode, bits = sample(row, [(t, SITE, 1) for t in range(through+1)], backend,
                        flip=flip, flips=flips)
    return mode, observe(bits), observe(bits, full=True)
