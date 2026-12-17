"""Read a repeating Rule 30 halt signal on one fixed column, at every tick."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, START
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, detect
from research.tag_relay_apex.pin_retry.tag_relay_apex_pin_retry import step, tick
from research.tag_relay_apex.bridge import tag_relay_apex_bridge as bridge
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.overview import tag_relay_apex_return as rotate
from research.tag_relay_apex.tag import tag_relay_apex_tag as tag


LABEL = tuple(5 if m == 3 else i for m, i in enumerate(pin.ENCODE))
COMMANDS = tuple(tuple(tuple(LABEL[step(s, m, u)] for u in range(2))
                       for m in range(8)) for s in range(5))
SELECT = tuple(LABEL[int(i == 11)] for i in range(16))
BOOT = 6*tag.PERIOD + rotate.period(0) + bridge.FULL_COST


def schedule(k):
    """Start tick of retry k, counting from zero and excluding the opening."""
    return BOOT + (5*k+9)*pin.PERIOD + START


def board(i, copies, backend="auto"):
    """Only the eastern phase depends on i. One extra command guards the end."""
    if i not in range(16) or copies < 0:
        raise ValueError("expected a phase in 0..15 and nonnegative retry count")
    y = pin.supply(COMMANDS*(copies+1)+COMMANDS[:1], backend=backend)
    y = pin.launch(bridge.target(bridge.compile(SELECT), y, backend), backend)
    y = rotate.issue(0, y, backend)
    x = tag.board(i, 6, y, backend=backend)
    if x.start != -BOOT-(5*(copies+1)+1)*pin.PERIOD:
        raise AssertionError("wrong western width")
    return x


@dataclass(frozen=True)
class Report:
    backend: str
    samples: int
    through: int
    words: tuple
    sent: str
    delivered: str
    hits: tuple


def retry_result(sent, delivered):
    """Require an actual high opening as well as delivery of all four bits."""
    return tuple(schedule(k-1) for k in range(1, len(sent)//5)
                 if sent[0] == delivered[0] == "1" and delivered[5*k:5*k+4] == "0110")


def replay(i, copies=1, *, flips=(), cut=False, backend="auto"):
    """Run one physical cone. Compare every complete sparse and dense test.

    A flip is indexed among visits including the opening and check slots.
    cut complements the last append decision on initial word 011.
    """
    n = 5*(copies+1)
    flips = set(flips)
    if any(j not in range(n) for j in flips) or (cut and i != 3):
        raise ValueError("invalid visit, or cut requested outside phase 3")
    x = board(i, copies, backend)
    end = BOOT+n*pin.PERIOD+LENGTH-1
    points = [(t, SITE, 1) for t in range(end)]
    points += [(k*tag.PERIOD, 0, max(WIDTHS)) for k in range(7)]
    points += [(BOOT+tick(j), pin.SITE, 1) for j in range(n)]
    points.sort()
    edits = [(BOOT+tick(j), pin.SITE) for j in sorted(flips)]
    if cut:
        edits.insert(0, (103892, 168))
    engine, raw = sample(x, points, backend, flips=edits)
    column = "".join(v for (_, j, _), v in zip(points, raw) if j == SITE)
    words = []
    sent = []
    for (_, j, _), value in zip(points, raw):
        if j == 0:
            phases = [m for m in range(16) if value.startswith(word(PHASES[m], WIDTHS[m]))]
            if len(phases) != 1:
                raise AssertionError(("invalid tag phase", phases))
            words.append(tag.WORDS[phases[0]])
        if j == pin.SITE:
            sent.append(value)
    if words[0] != tag.WORDS[i]:
        raise AssertionError("initial word")
    for k in range(6):
        target = "" if cut and k == 5 else tag.step(words[k], k)
        if words[k+1] != target:
            raise AssertionError(("tag transition", k, words[k+1], target))
    sent = "".join(sent)
    received = "".join(str(int(bit) ^ (j in flips)) for j, bit in enumerate(sent))
    m = int(words[-1] == "")
    for j, u in enumerate(received):
        if int(sent[j]) != m & 1:
            raise AssertionError(("generated pin", j, m, sent[j]))
        m = step(j % 5, m, int(u))
    hits = detect(column)
    if hits != detect(column, dense=True) or hits != retry_result(sent, received):
        raise AssertionError(("alarm", hits, sent, received))
    return Report(engine, len(column), end-LENGTH, tuple(words), sent, received, hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=range(16))
    parser.add_argument("--copies", type=int, default=1)
    parser.add_argument("--flip", type=int, action="append", default=[])
    parser.add_argument("--cut", action="store_true")
    args = parser.parse_args()
    result = replay(args.phase, args.copies, flips=args.flip, cut=args.cut)
    print(result)
    print("Completed sparse reads", tuple(t+PROBES[-1] for t in result.hits))
    print("Completed dense reads", tuple(t+LENGTH-1 for t in result.hits))
