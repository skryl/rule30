from itertools import product
import unittest

from research.track.mesh import track_mesh as mesh
from research.track.station import track_station as station


class MeshTests(unittest.TestCase):
    def test_installation(self):
        with self.assertRaises(ValueError):
            mesh.Mesh((), {1})
        with self.assertRaises(ValueError):
            mesh.Mesh(("0",), set())
        with self.assertRaises(ValueError):
            mesh.replay("1", ("",), -2)

    def test_unwritten(self):
        for word, rules, send, stop in (("0", ("1",), 13, 25), ("1", ("",), 9, 21)):
            early = mesh.replay(word, rules, stop-1, "python", 2)
            self.assertEqual(early.launch, (send, 7))
            self.assertIsNone(early.stop)
            full = mesh.replay(word, rules, stop+60, "python")
            self.assertEqual(full.stop, stop)
            self.assertFalse(full.mirrors)

    def test_first_at_source(self):
        r = mesh.replay("1", ("0",), 170, "python")
        self.assertEqual(r.mirrors, [(29, 11)])
        self.assertEqual(r.completions, [(73, 7), (130, 16)])
        self.assertEqual(r.stop, 151)

    def test_scales_and_offsets(self):
        # The latest allowed reply creates the mirror only one
        # microtick before the slow pulse contacts it.
        for span in (2, 4, 8):
            for lag in (0, span+1, 5*span-1):
                for extra in (0, 1, 4):
                    m = mesh.Mesh(("0",), {1})
                    origin = 3
                    m.cells[origin] = mesh.Cell(wait=0, left=extra)
                    m.inbox[origin] = {"slow": (0, extra == 0)}
                    events = []
                    end = (8+extra)*span
                    for t in range(end+1):
                        if t in (lag, lag+2*span):
                            m.inbox.setdefault(origin, {})["reply"] = True
                        for name, d, _ in m.tick("", False, None):
                            events.append((name, t, d))
                    x = span//2
                    self.assertIn(("mirror", lag+5*x, origin+x), events)
                    self.assertIn(("turn", 15*x, origin+x), events)
                    self.assertIn(("done", end, origin), events)
                    self.assertFalse(m.inbox)
                    self.assertFalse(any(c.mirror for c in m.cells.values()))

    def test_short_inputs(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = mesh.replay(word, rules, 440, "python")
                b = station.replay(word, rules, 440, "python")
                self.assertEqual([(t-d)//2 for t, d in a.completions],
                                 b.completions[:len(a.completions)])
                self.assertEqual([((t-d)//2, bit) for t, d, bit in a.heads],
                                 b.heads[:len(a.heads)])
                if b.halt is None:
                    self.assertIsNone(a.stop)
                elif b.halt < 150:
                    self.assertIsNotNone(a.stop)

    @unittest.skipUnless(mesh.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = mesh.replay(word, ("0", "10"), 66000)
            b = mesh.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.heads[2], (5031, 17, 1))
                self.assertEqual(a.mirrors, [(198, 48), (18370, 2074)])
                self.assertEqual(a.launch, (65470, 40))
                self.assertEqual(a.stop, 65520)
            else:
                self.assertEqual(a.heads[2], (39587, 17, 0))
                self.assertEqual(a.mirrors, [(203, 39), (2230, 272)])
                self.assertIsNone(a.launch)
                self.assertIsNone(a.stop)


if __name__ == "__main__":
    unittest.main()
