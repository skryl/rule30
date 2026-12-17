"""Recharging X requires only fixed 10 and 010 words in its own lane."""
from itertools import product
from unittest import TestCase

from research.double.live.double_live import seed
from research.double.live_drain.double_live_drain import ALARM, START, WIDTH, control, more
from research.general.orbits.orbits import sample


def install(x, y):
    # Each B bead belongs to the second half of a frame.
    b = "0100"*x + "000100"*(y+1)
    return seed(b, "11"*(y+1), 0x8931)


def steps(x, y):
    """Minsky semantics with the instruction lengths from Bounce.follow."""
    t, pc = 0, "loop"
    while True:
        if pc in ("stop", "inc"):
            yield t, pc, False
            if pc == "stop":
                return
            x += 1
            pc, t = "loop", t+5
            continue
        if pc in ("test", "gate", "sink"):
            nz = x > 0
            x = max(0, x-1)
        else:
            nz = y > 0
            y = max(0, y-1)
        yield t, pc, nz
        if pc == "loop":
            pc, t = ("test" if nz else "gate"), t+122
        elif pc == "test":
            pc, t = ("extra", t+6) if nz else ("inc", t+1)
        elif pc == "gate":
            pc, t = ("stop", t+1) if nz else ("sink", t+262)
        elif pc == "extra":
            pc, t = ("loop" if nz else "sink"), t+128
        else:
            t += 256 if nz else 384


class BounceTest(TestCase):
    def test_recharge_and_detector(self):
        for x, y in product(range(4), range(10)):
            row = install(x, y)
            ticks = 256*x+384*(y+2)
            windows = ((t, START, WIDTH) for t in range(ticks+1))
            _, strips = sample(row, windows, "python")
            visits = set()
            for t, pc, nz in steps(x, y):
                if t > ticks:
                    break
                raw = strips[t]
                label = control(raw)
                if label == "stop" and raw[2-START] == "1":
                    label = "inc"
                self.assertEqual(label, pc)
                self.assertEqual(more(label, raw), nz)
                visits.add((t, pc, nz))
            hit = y%2 == 0 if y < 2*x else (y-2*x)%3 == 1
            alarms = [t for t, raw in enumerate(strips) if raw[-64-START:] == ALARM]
            self.assertEqual(alarms, [128*y+123] if hit else [])
            for k in range(max(0, (y-2*x)//3)):
                base = 256*x + 384*k
                self.assertIn((base+122, "test", False), visits)
                self.assertIn((base+123, "inc", False), visits)
                self.assertIn((base+250, "test", True), visits)
                self.assertIn((base+256, "extra", True), visits)
