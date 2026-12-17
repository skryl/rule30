"""Feed a generated Penta singleton to a stationary Heddle register."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import answers, combine, LANE
from research.double_relay_bobbin_track.switchback_skip.double_relay_bobbin_track_switchback_skip import past
from research.flare.first.flare_first import bit
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import packed, TICK
from research.general.rule30.rule30 import Row, binary

MEMORY = word(0x198D8A2CE >> 2, 32)
LEFT_EDGE = -3 - 32 * TICK
LEFT = "".join(str(bit(96 - 71 * TICK - 1 - j)) for j in range(143))
# Sites 3 through 8 in increasing spatial order. The table index is a+2*b.
OPS = {"xor": ("001000", 6), "nor": ("000110", 1), "or": ("011110", 14),
       "inhibit": ("000000", 4), "implies": ("110110", 11)}


def logic(operation, register):
    if operation not in OPS or register not in (0, 1):
        raise ValueError("need a supported gate and a binary register")
    return str(int(register)) + OPS[operation][0]


@lru_cache(maxsize=1)
def preparation():
    """The two strict histories must agree before any inverse is taken."""
    target = "".join(str(bit(99 + i)) for i in range(-3 - 31 * TICK, -3)) + "10001"
    pins = tuple(past("10"))
    if pins != tuple(past("01")):
        raise AssertionError("western preparation depends on the source")
    return target, pins


@lru_cache(maxsize=16)
def controller(field="", backend="auto"):
    target, pins = preparation()
    return preload(target + field, TICK, pins, backend)


def board(raw, field="", backend="auto"):
    if raw not in ("10", "01"):
        raise ValueError("expected a Bridge input")
    if field:
        binary(field)
    return Row(controller(field, backend) + word(packed(raw), 8803), LEFT_EDGE, LEFT)


def contact(field):
    return 2776, 4389 + len(field)


@dataclass(frozen=True)
class Trace:
    source: int
    port: int
    column: str
    register: str
    window: int


def replay(raw, field="", rounds=24, *, flip=False, backend="auto"):
    """Edit only the actual generated symbol, after observing it, if requested."""
    if type(rounds) is not int or rounds < 1:
        raise ValueError("need a positive number of rounds")
    row = board(raw, field, backend)
    stop = 11 * rounds
    n = len(field)
    shift = 1640 + n
    generated = contact(field)
    # The second opening costs 275 or 19 according to the first write.
    t1 = 8 * ((275 if raw == "10" else 19) + 8)
    visits = [(152, 145 + shift, raw[0]), (t1, t1 - 16 + shift, raw[1]),
              (1752, 1725 + shift, raw[0]), (*generated, raw[1])]
    visits.sort()
    probes = [(t, x, 1) for t, x, _ in visits] + [(TICK, 2, n+56)]
    probes.extend((TICK + i, -3, 7) for i in range(stop+1))
    _, traces = sample(row, probes, backend, flip=generated if flip else None)
    if list(traces[:4]) != [v for _, _, v in visits]:
        raise AssertionError("incorrect earlier head, mask or generated command")
    source = int(traces[3])
    image = traces[4]
    if not image.startswith(field) or int(image[n]) != (source ^ flip):
        raise AssertionError("incorrect gate input or command")
    suffix = traces[5:]
    col = "".join(w[5] for w in suffix)
    for i, w in enumerate(suffix):
        if i % 11 == 0 and w[:5] != "10001":
            raise AssertionError("controller did not return")
        value = int(w[3 + LANE[i % 11]])
        if i and value != expect:
            raise AssertionError("wrong gate transition")
        expect = combine(i % 11, value, int(w[6]))
    if answers(col) != tuple((i, int(col[i])) for i in range(11, stop+1, 11)):
        raise AssertionError("announcement mismatch")
    if field == MEMORY:
        fired = tuple(i for i in range(len(col)-4) if col.startswith("01011", i))
        expected = tuple(range(65, len(col)-4, 11)) if int(image[n]) else ()
        if fired != expected or any(v != image[n] for v in col[66::11]):
            raise AssertionError("wrong stored signal")
    if not n and int(col[2]) != (source ^ flip):
        raise AssertionError("wrong NOR response")
    return Trace(source, int(image[n]), col, col[::11], int(image[n:][::-1], 2))


if __name__ == "__main__":
    for field in ("", logic("xor", 0), logic("xor", 1), MEMORY):
        for w in ("10", "01"):
            for edit in (False, True):
                trace = replay(w, field, flip=edit)
                print(field or "direct", w, "flip", edit, "port", trace.port,
                      "register", trace.register)
