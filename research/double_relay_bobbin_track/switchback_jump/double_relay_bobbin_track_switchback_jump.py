"""A generated head selects a live opcode, pin and appointment in Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.switchback.double_relay_bobbin_track_switchback import PROBES, pattern, starts
from research.double_relay_bobbin_track.switchback_fork import double_relay_bobbin_track_switchback_fork as fork
from research.double_relay_bobbin_track.switchback_skip import double_relay_bobbin_track_switchback_skip as skip
from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import controls, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import TICK, packed
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import geometry, station


KEYS = (
    "SFSSSSSFSSSSFSSSSFSSSSSSSSSSAF",
    "SSSSSFFSSSSSSFSFFSSASSSSSSSSSS",
    "SFSSSSSSFSSSFFASSSSSASSSSSSSSS",
    "SSASSSASSSSSSSSSSSSFSSSSSFSASF",
    "SASSSSFSSSSAFSSSSFSSSSSASSSSSS",
    "SASSSSFSSSSAASFSSSSSSFSSSSSSSS",
    "SSFASSFSSSFSSSFSSSSSSFSSSSSSSS",
    "SASFSSFFSSFSSSSFSSSSSSSSSSSSSS",
    "SSSSSSAAFSSSFSSSSSAASSSSSSSSSS",
    "SSSSSSFSSSSSSSSSAFSSSSSFFSSFSS",
    "ASASSSSSSFSSASFSSSSSSFSSSSSSSS",
    "SSSFASSSSSSSSFSSSSSFSSSSFSASSS",
    "SSSSSSSSSSASSSFSSSSFSASSFASSSS",
    "SFSSSSSSFSSSFSFSASASSSSSSSSSSS",
    "FSSSSSSSSSFSSSFSSSSFSSASSSASSS",
    "SSSSSSAAFSSSSFSSSFSSSSSSSSSSFS",
)
SLOT = 45870
BRIDGE = 32300
LEAD = (10865, 43187)
ALERT = (2109, 15679)
CUT = (fork.CUT5, fork.CUT)
PORT = (-1660, -1638)
DUE = (12974, 12996)
GAPS = {(0, 0): 45870, (0, 1): 59440, (1, 0): 78170, (1, 1): 91740}
LENGTH = 395*19+29
PARITY = (12, 12, 3)


def evaluate(mask, pin, value):
    if type(mask) is not int or not 0 <= mask < 16 or pin not in (0, 1) or value not in (0, 1):
        raise ValueError("expected a four-bit mask and two bits")
    return (mask >> (pin+2*value)) & 1


def dispatch(mask):
    """COPY then one of two unary programs, selected by the first bit."""
    return (12, *(sum(evaluate(mask, b, v) << (s+2*v)
                      for v in range(2) for s in range(2)) for b in range(2)))


def check():
    for f, key in enumerate(KEYS):
        if geometry((key,)) != (2551, BRIDGE):
            raise AssertionError(("clock", f))
        for j, label in enumerate((12, 13, 10, 6)):
            goal = 5-evaluate(f, j % 2, j//2)
            if station((key,), label) != goal:
                raise AssertionError(("logic", f, label, goal))
        if station((key,), 5) != 6:
            raise AssertionError(("bypass", f))


def detect(column, dense=False):
    candidates = (t for t in starts(column) if t+LENGTH <= len(column))
    if dense:
        return tuple(t for t in candidates if column.startswith(pattern()[:LENGTH], t))
    return tuple(t for t in candidates if all(column[t+j] == "1" for j in PROBES[:19]))


def join(a, b):
    """Identify two successive announcements from only their spacing."""
    for (first, second), gap in GAPS.items():
        if b-a == gap:
            return ((a+LEAD[first], PORT[first]), (b+LEAD[second], PORT[second]))
    raise ValueError("invalid pulse spacing")


@lru_cache(maxsize=8)
def west(program, count, backend="auto"):
    check()
    if not program or count <= 0:
        raise ValueError("empty program or no slots")
    for f in program:
        evaluate(f, 0, 0)
    future = ""
    for i in reversed(range(count)):
        future = issue(fork._supply(KEYS[program[(i+1) % len(program)]], future, backend), backend)
    lower = fork._supply(KEYS[program[0]], future, backend)
    suffix = preload(lower, 574, controls()[1][24:], backend)+word(fork.CUT, 798)
    if len(suffix) != 574+BRIDGE+count*SLOT+224:
        raise AssertionError("western support")
    return preload(suffix, TICK, tuple(skip.past("10")), backend)


def board(raw, program=PARITY, count=5, backend="auto", *, aux=0):
    if raw not in skip.RAW:
        raise ValueError("expected 10 or 01")
    lower = west(tuple(program), count, backend)
    if aux not in (0, 1):
        raise ValueError("expected auxiliary bit")
    return Row(lower+word(packed(raw), 8803)+"0"*5694+str(int(aux)), -8801-len(lower))


@dataclass(frozen=True)
class Report:
    engine: str
    contacts: tuple
    hits: tuple
    through: int


def replay(raw, program=PARITY, count=5, *, aux=0, flip=False, edits=(), backend="auto"):
    """Flips apply immediately after measuring a cell at the stated tick."""
    program = tuple(program)
    x = board(raw, program, count, backend, aux=aux)
    changes = tuple(edits)+((skip.GENERATED,) if flip else ())
    if len(set(changes)) != len(changes):
        raise ValueError("duplicate edits")
    launch = TICK+574+BRIDGE
    stop = launch+SLOT*count+fork.SITE
    points = [(t, skip.SENSOR, 1) for t in range(TICK, stop+1)]
    points.extend(((*skip.GENERATED, 1), (TICK, PORT[1], 1),
                   (TICK+574, skip.ORIGIN, max(WIDTHS))))
    for i in range(count):
        t = launch+SLOT*i
        points.extend((t+u, skip.ORIGIN, max(WIDTHS)) for u in (0, 13570, SLOT))
        points.extend((t+DUE[b], PORT[b]-798, 799) for b in range(2))
    points.sort()
    engine, values = sample(x, points, backend, flips=changes)
    obs = {(t, j): z for (t, j, _), z in zip(points, values) if j != skip.SENSOR}
    column = "".join(z for (_, j, _), z in zip(points, values) if j == skip.SENSOR)
    hits = tuple(t+TICK for t in detect(column))
    if hits != tuple(t+TICK for t in detect(column, dense=True)):
        raise AssertionError("two recognizers disagree")

    def label(t, i):
        if not obs[t, skip.ORIGIN].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("wrong physical label", t, i, obs[t, skip.ORIGIN]))

    bit = int(obs[skip.GENERATED])
    v = int(obs[TICK, PORT[1]])
    if bit != skip.RAW.index(raw) or v != bit ^ int(flip):
        raise AssertionError(("head", raw, bit, v, flip))
    v ^= (TICK, PORT[1]) in changes
    label(TICK+574, (13, 6)[v])
    out = evaluate(program[0], 1, v)
    mode = 5-out
    contacts = [(TICK, PORT[1], 0, v, out)]
    expected = []
    queries = []
    for i in range(count):
        t = launch+SLOT*i
        label(t, mode)
        if mode in (4, 5):
            pin = 5-mode
            expected.append(t+ALERT[pin])
            queries.append((expected[-1]+LEAD[pin], PORT[pin]))
        if mode == 4:
            label(t+13570, 5)
            mode = 6
        else:
            pin = mode-5
            tick, site = t+DUE[pin], PORT[pin]
            cells = obs[tick, site-798]
            if cells[:-1] != word(CUT[pin], 798):
                raise AssertionError(("aperture", tick, site))
            fresh = int(cells[-1]) ^ int((tick, site) in changes)
            label(t+13570, ((12, 10), (13, 6))[pin][fresh])
            out = evaluate(program[(i+1) % len(program)], pin, fresh)
            contacts.append((tick, site, i+1, fresh, out))
            mode = 5-out
        label(t+SLOT, mode)
    if tuple(expected) != hits:
        raise AssertionError(("extra or missing pulse", expected, hits))
    for i, (a, b) in enumerate(zip(hits, hits[1:])):
        if join(a, b) != tuple(queries[i:i+2]):
            raise AssertionError(("wrong pin", a, b))
    if [q[:2] for q in contacts[1:]] != queries[:len(contacts)-1]:
        raise AssertionError("wrong appointments")
    for t, j in edits:
        if (t, j) not in (q[:2] for q in contacts) and not (t == 0 and j > 5525):
            raise ValueError("only a live contact or an initial cell east of 5525 may change")
    return Report(engine, tuple(contacts), hits, stop)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--count", type=int, default=5)
    cli.add_argument("--aux", type=int, choices=(0, 1), default=0)
    cli.add_argument("--function", type=int, default=6, help="four-bit truth table, default XOR")
    args = cli.parse_args()
    for raw in skip.RAW:
        for change in (False, True):
            print(raw, "flip", change, replay(raw, dispatch(args.function), args.count,
                                               aux=args.aux, flip=change, backend=args.backend))


if __name__ == "__main__":
    main()
