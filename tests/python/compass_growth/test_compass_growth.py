import unittest

from research.compass_growth.overview.compass_growth import (
    Layout, Point, decode, distances, handoff, initial, input_word, replay, suppress,
)
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowth(unittest.TestCase):
    def test_seed(self):
        self.assertEqual(input_word(0, 0), "1000")
        self.assertEqual(input_word(2, 1), "101101")
        for x, y in ((0, 0), (2, 1), (0, 3), (3, 0)):
            d, p = initial(x, y)
            self.assertEqual(d.balances(p), (x, y))
            row = d.encode(p, "python")
            t = d.time(p)
            raw = list(Row("1").cone(-t, t, t))[-1]
            self.assertEqual(row, Row("".join(map(str, raw)), x+y-2*t))

    def test_all_splits(self):
        for total in range(7):
            for x in range(total+1):
                with self.subTest(x=x, y=total-x):
                    d = Layout(total)
                    _, log = replay(x, total-x, 3, "python")
                    self.assertEqual((log[0].x, log[0].y), (x, total-x))
                    self.assertEqual((log[-1].x, log[-1].y), (d.amount(3), 0))
                    for a, b in zip(log, log[1:]):
                        self.assertEqual((b.x-a.x, b.y-a.y), {
                            "X to Y": (-1, 1), "Y to X": (1, -1), "grow X": (1, 0),
                            "turn": (0, 0), "advance": (0, 0),
                        }[a.action])
                        if a.close:
                            self.assertEqual(a.written, b.direction)
                        else:
                            self.assertEqual(b.tick, a.tick+1)

    def test_growth_and_simultaneous_writes(self):
        d, _ = initial(2, 1)
        self.assertEqual([d.amount(j) for j in range(4)], [3, 6, 6, 10])
        self.assertEqual([Layout(n).index for n in (0, 3, 4, 6, 7)], [5, 5, 6, 6, 8])
        _, log = replay(2, 1, 3)
        self.assertEqual([(v.tick, v.x, v.y, v.written) for v in log if v.close], [
            (2, 0, 3, 0), (37, 6, 0, 1), (101, 0, 6, 0),
            (165, 6, 0, 1), (293, 0, 6, 0), (425, 10, 0, 1),
        ])
        self.assertEqual([v.tick for v in log if v.action == "grow X"],
                         [34, 35, 36, 421, 422, 423, 424])
        # At level one the two return tests coincide on adjacent rays.
        t = d.time(Point(1, False, d.finish(1)))
        _, pair = sample(Row("1"), [(t+i, t+i+d.ray(2)-d.total, 2) for i in (0, 1)])
        self.assertEqual(pair, ["00", "11"])

    def test_current_row_only(self):
        for total in (0, 3, 6, 7):
            d = Layout(total)
            for j in range(3):
                for out in (True, False):
                    for age in {d.start, d.finish(j), d.finish(j if out else j+1)}:
                        point = Point(j, out, age)
                        raw = d.encode(point, "python")
                        for width in (d.precision(j), d.precision(j)+2):
                            r = distances(width)[-1]
                            # Replace both exteriors immediately outside the proven aperture.
                            cropped = Row(cone(raw, -r, r+1), -r, "1", "1")
                            self.assertEqual(decode(cropped, width), (d, point))

    def test_whole_active_rows(self):
        for x, y in ((0, 0), (3, 0), (2, 2)):
            d, p = initial(x, y)
            seed = d.encode(p)
            _, log = replay(x, y, 2)
            for event in log:
                target = d.encode(event.point, "python")
                window = (event.tick, event.tick+target.start-1, len(target.data)+2)
                _, (bits,) = sample(seed, [window], "python")
                self.assertEqual(bits, "0"+target.data+"0")

    def test_both_direction_writes(self):
        for x, y in ((0, 0), (2, 1), (1, 3)):
            for turn in range(6):
                _, (ordinary, edited) = handoff(x, y, turn, "python")
                self.assertEqual(ordinary.old, turn % 2)
                self.assertEqual(ordinary.new, ordinary.old)
                self.assertEqual(edited.new, 1-ordinary.new)
                if not turn % 2:
                    self.assertLess(edited.stop, ordinary.stop)
                else:
                    self.assertTrue(edited.stop is None or edited.stop > ordinary.stop)
        _, (a, b) = handoff(2, 1, 0)
        self.assertEqual((a.edit, a.entry, a.stop, b.stop), ((3, -3), 31, 14, 7))

    def test_early_flag(self):
        for turn in range(6):
            _, _, (a, b) = suppress(2, 1, turn)
            self.assertEqual(a[0][0], b[0][0])
            self.assertEqual((a[0][2], b[0][2]), ("1", "0"))
            self.assertEqual((a[1], b[1]), (str(turn % 2), str(1-turn % 2)))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        fast, normal = replay(2, 5, 4)
        self.assertNotEqual(fast, "python")
        self.assertEqual(replay(2, 5, 4, "python")[1], normal)

    def test_validation(self):
        for call in (lambda: initial(-1, 2), lambda: initial(1, -3),
                     lambda: replay(2, 0, 0), lambda: handoff(1, 2, -1),
                     lambda: suppress(1, 2, 0), lambda: decode(Row("1"), 7),
                     lambda: decode(Row("0"), 8), lambda: decode(Row("1", 9), 8),
                     lambda: Layout(1).encode(Point(0, True, 0))):
            with self.assertRaises(ValueError):
                call()
