"""Two-mode generated gate into a recurring Rule 30 instruction selector."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.double_relay_bobbin_track.switchback_fork import double_relay_bobbin_track_switchback_fork as fork
from research.double_relay_bobbin_track.switchback_jump import double_relay_bobbin_track_switchback_jump as jump
from research.penta.logic import penta_logic as logic
from research.flare.first.flare_first import bit, step
from research.flare.tidepool.flare_tidepool import WEST
from research.forward_loom.b75_diagonal.forward_loom_b75_diagonal import controls, issue
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DATE = 6872
ORIGIN = -218
SENSOR = ORIGIN+fork.SITE
PORT = (-16, 6)
CONTACT = (1312, 1329)
SEPARATION = 9271


def past():
    stock = "".join(str(bit(135+j)) if j < 0 else WEST[j]
                    for j in range(6-DATE, 8))
    x = int(stock[::-1], 2)
    for _ in range(DATE):
        yield x & 3
        x = step(x)


@lru_cache(maxsize=8)
def western(program, count, backend):
    """One fixed western strip, including the last stationary opening."""
    jump.check()
    if not program or count < 1:
        raise ValueError("expected a program and at least one slot")
    for f in program:
        jump.evaluate(f, 0, 0)
    future = ""
    for i in reversed(range(count)):
        key = jump.KEYS[program[(i+1) % len(program)]]
        future = issue(fork._supply(key, future, backend), backend)
    lower = fork._supply(jump.KEYS[program[0]], future, backend)
    contact = preload(lower, 574, controls()[1][24:], backend)+word(fork.CUT, 798)
    edge = preload(contact, DATE, tuple(past()), backend)
    filler = "".join(str(bit(135+i)) for i in range(6-DATE, 0))
    return edge+filler+WEST


def board(p, a, b, program=jump.PARITY, count=5, backend="auto"):
    pre = western(tuple(program), count, backend)
    return Row(pre+word(logic.word(p, a, b), 22), 8-len(pre))


def twin(b, c, count=5, backend="auto", separation=SEPARATION):
    if separation < 6871:
        raise ValueError("second patch overlaps the first delivery cone")
    first = board(0, 0, b, count=count, backend=backend)
    second = word(logic.word(0, 0, c), 22)
    return Row(first.data+"0"*(separation-22)+second, first.start)


def visit(x, offset=0, backend="auto"):
    """Run the physical six-command observer in translated coordinates."""
    delta = 220099-offset
    local = Row(x.data, x.start+delta, x.left, x.right)
    return tuple((t, j-delta, v) for t, j, v in logic.replay(local, backend))


def follow(x, count, edits, backend):
    """Check every complete column signature, gate label and raw appointment."""
    if count < 4:
        raise ValueError("need at least four slots")
    launch = DATE+574+jump.BRIDGE
    stop = launch+jump.SLOT*count+fork.SITE
    points = [(t, SENSOR, 1) for t in range(DATE, stop+1)]
    points.extend(((DATE, PORT[1], 1), (DATE+574, ORIGIN, max(WIDTHS))))
    for i in range(count):
        t = launch+jump.SLOT*i
        points.extend((t+u, ORIGIN, max(WIDTHS)) for u in (0, 13570, jump.SLOT))
        points.extend((t+jump.DUE[b], PORT[b]-798, 799) for b in range(2))
    points.sort()
    engine, values = sample(x, points, backend, flips=edits)
    obs = {(t, j): z for (t, j, _), z in zip(points, values) if j != SENSOR}
    column = "".join(z for (_, j, _), z in zip(points, values) if j == SENSOR)
    hits = tuple(t+DATE for t in jump.detect(column))
    if hits != tuple(t+DATE for t in jump.detect(column, dense=True)):
        raise AssertionError("recognizers disagree")

    def label(t, i):
        if not obs[t, ORIGIN].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError(("wrong physical label", t, i, obs[t, ORIGIN]))

    v = int(obs[DATE, PORT[1]])
    label(DATE+574, (13, 6)[v])
    mode = 5-v
    contacts = [(DATE, PORT[1], 0, v, v)]
    expected = []
    for i in range(count):
        t = launch+jump.SLOT*i
        label(t, mode)
        if mode in (4, 5):
            expected.append(t+jump.ALERT[5-mode])
        if mode == 4:
            label(t+13570, 5)
            mode = 6
        else:
            pin = mode-5
            tick, site = t+jump.DUE[pin], PORT[pin]
            cells = obs[tick, site-798]
            if cells[:-1] != word(jump.CUT[pin], 798):
                raise AssertionError(("aperture", tick, site))
            fresh = int(cells[-1])
            label(t+13570, ((12, 10), (13, 6))[pin][fresh])
            out = jump.evaluate(jump.PARITY[(i+1) % 3], pin, fresh)
            contacts.append((tick, site, i+1, fresh, out))
            mode = 5-out
        label(t+jump.SLOT, mode)
    if tuple(expected) != hits:
        raise AssertionError(("extra or missing pulse", expected, hits))
    for i, (a, b) in enumerate(zip(hits, hits[1:])):
        for j, (t, pos) in enumerate(jump.join(a, b)):
            if i+j+1 < len(contacts) and contacts[i+j+1][:2] != (t, pos-jump.skip.ORIGIN+ORIGIN):
                raise AssertionError(("wrong pin", a, b))
    return jump.Report(engine, tuple(contacts), hits, stop)


def single(p, a, b, *, flip=False, count=5, backend="auto"):
    x = board(p, a, b, count=count, backend=backend)
    last = visit(x, backend=backend)[-1]
    out = int(not (a and b)) if p else a ^ b
    if last != (*CONTACT, 1-out):
        raise AssertionError("wrong generated singleton")
    item = follow(x, count, [CONTACT] if flip else [], backend)
    if item.contacts[0][3] != out ^ int(flip):
        raise AssertionError("first decision")
    return item


def replay(b, c, *, flip_first=False, flip_second=False, count=5, backend="auto"):
    x = twin(b, c, count, backend)
    left = visit(x, backend=backend)[-1]
    right = visit(x, SEPARATION, backend)[-1]
    other = (CONTACT[0], CONTACT[1]+SEPARATION)
    if left != (*CONTACT, 1-b) or right != (*other, 1-c):
        raise AssertionError(("wrong generated pair", left, right))
    edits = ([CONTACT] if flip_first else [])+([other] if flip_second else [])
    item = follow(x, count, edits, backend)
    a, d = item.contacts[:2]
    if a[3] != b ^ int(flip_first):
        raise AssertionError("wrong initial selection")
    if not flip_first and d[3] != ((1-c) ^ int(flip_second)):
        raise AssertionError(("second admission", left, right, d))
    if d[4] != a[3] ^ d[3]:
        raise AssertionError("wrong operation")
    return item


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--count", type=int, default=5)
    cli.add_argument("--flip-first", action="store_true")
    cli.add_argument("--flip-second", action="store_true")
    args = cli.parse_args()
    for b, c in product(range(2), repeat=2):
        item = replay(b, c, flip_first=args.flip_first, flip_second=args.flip_second,
                      count=args.count, backend=args.backend)
        print(b, c, item)


if __name__ == "__main__":
    main()
