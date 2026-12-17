"""Swift receiver with one fixed three-slot hold.

This sparse model only visits highs. The static western controls decide
when to listen. The channel delivers three identical copies of every
tap with no knowledge of the trit, token, header, or live phase.
"""
from argparse import ArgumentParser
from collections import deque

from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.nine.penta_toll_swift_nine import Event, Nine, contacts, panel
from research.penta.triad.penta_triad import base, toggle


class Repeat(Nine):
    def marked(self, j):
        for _ in range(self.depth+1):
            if j % 3 == 2:
                return True
            j //= 9
        return False

    def permit(self, j):
        if j < 0:
            raise ValueError("negative slot")
        parent = j//9
        if not self.marked(parent):
            return False
        digit = self.read(parent)[1] if self.marked(parent//9) else 2
        return j % 3 == digit


def copies(delay, k):
    """All three dates depend only on the ordinal of the raw sample."""
    j = delay+3*k
    return range(j, j+3)


def service(code, pc, x, y, visits):
    """Compute emissions from exact local contacts and use an external hold."""
    word = base(encode(pc, x, y))
    pending = deque(code.period*(len(word)+i)+code.root(a) for i, a in enumerate(word))
    q = False
    for _ in range(visits):
        if not pending:
            return
        j = pending.popleft()
        if not code.permit(j):
            raise AssertionError(("closed", j))
        a, _ = code.read(j)
        mode, _ = panel(code.program, a)
        lamps = contacts(mode, q, True)
        dates = []
        for i, high in enumerate(lamps):
            if high:
                # No trit in the copy rule. Only the physical receive gate
                # sees the program, as in the Lean filter.
                date, = (u for u in copies(code.period, 3*j+i) if code.permit(u))
                dates.append(date)
        if dates and pending and pending[-1] >= dates[0]:
            raise AssertionError("out-of-order group")
        pending.extend(dates)
        alarm = 2*PERIOD*j+ANCHOR if mode == "stop" and not q else None
        q ^= toggle(code.program, a)
        yield Event(j, a, q, tuple(dates), alarm, len(pending))


def fixture(tail, *, trit=0, flip=None, backend="auto", full=True):
    """Short physical test. A separate diagnostic can invert one open pickup."""
    from research.penta_toll_swift.overview.penta_toll_swift import replay

    if trit not in range(3):
        raise ValueError("expected a trit")
    program = (("oneLow", False), ("triple", False), ("skip", False)) + (("stop", False),)*3
    admissions = (True, False) + tuple(trit == r for r in range(3)) + (False,)
    return replay(tail, program, admissions=admissions, backend=backend, full=full, flip=flip)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--visits", type=int, default=125)
    parser.add_argument("--x", type=int, default=1)
    args = parser.parse_args()
    code = Repeat(TRANSFER)
    events = list(service(code, 0, args.x, 0, args.visits))
    hits = [(i, a.alarm) for i, a in enumerate(events) if a.alarm is not None]
    print("external three-slot hold", len(events), "visits,", len(hits), "reports,",
          "first (visit, tick)", hits[0] if hits else None)
