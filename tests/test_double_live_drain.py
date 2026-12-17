from itertools import product
from unittest import TestCase

from research.double.live_drain.double_live_drain import install, observe
from research.general.orbits.orbits import sample


def source(x, y, ticks):
    """Ordinary register semantics with explicit instruction durations."""
    pc, t = "loop", 0
    while t <= ticks:
        if pc == "stop":
            yield t, pc, False
            return
        positive = (x if pc in ("test", "gate", "sink") else y) > 0
        yield t, pc, positive
        if pc in ("test", "gate", "sink"):
            x = max(0, x-1)
        else:
            y = max(0, y-1)
        if pc == "loop":
            pc, t = ("test" if positive else "gate"), t+122
        elif pc == "test":
            pc, t = ("extra" if positive else "loop"), t+6
        elif pc == "gate":
            pc, t = ("stop", t+1) if positive else ("sink", t+6)
        elif pc == "extra":
            pc, t = ("loop" if positive else "sink"), t+128
        else:
            t += 256


class DrainTest(TestCase):
    def test_all_instructions(self):
        for x, y in product(range(5), range(7)):
            row = install(x, y, 0xFF32 ^ (x+y))
            ticks = 128*(y+3)+256*x
            result = observe(row, ticks, "python")
            self.assertEqual(result.visits, tuple(source(x, y, ticks)))
            self.assertEqual(result.hits, (128*y+123,) if y%2 == 0 and y < 2*x else ())

    def test_single_site_reprograms_entire_row(self):
        for n, y in product(range(3), range(4)):
            original = install(n, 2*n+y, 0x2A00)
            other = install(n+1, 2*n+y, 0x2A00)
            edit = 256*n+122
            left = other.start-edit
            width = len(other.data)+2*edit
            windows = [(edit, left, width), (edit+6, -187, 190), (edit+625, -187, 900)]
            _, raw = sample(original, windows, "python", flip=(edit, 1))
            _, target = sample(other, windows, "python")
            diff = [left+i for i, (a, b) in enumerate(zip(raw[0], target[0])) if a != b]
            self.assertEqual(diff, [1])
            self.assertEqual(raw[1:], target[1:])
            end = edit+768
            for a, b in ((original, other), (other, original)):
                changed = observe(a, end, "python", flip=edit)
                self.assertEqual(changed, observe(b, end, "python"))

    def test_conditional_debit(self):
        for j in (0, 1, 2, 8):
            row = install(0, j+2)
            ticks = 256+128*j
            keep = observe(row, ticks, "python")
            take = observe(row, ticks, "python", flip=122)
            self.assertIn((128, "loop", True), keep.visits)
            self.assertIn((128, "extra", True), take.visits)
            self.assertIn((128+128*j, "loop", True), keep.visits)
            self.assertIn((256+128*j, "loop", False), take.visits)
