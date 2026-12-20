from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_quad_pulse as pulse
from research.general.orbits.orbits import EXE


class QuadPulseTest(unittest.TestCase):
    def test_vertical_unscan(self):
        for span in (0, 1, 2, 5, 11, 12, 25, 100):
            trits = (visit.Q*10)[:span]
            for final in ("1", "00", "1101010001111010"):
                core = pulse.unscan(trits, final)
                result = visit.feed(int(core[::-1], 2), trits) % 2**len(final)
                self.assertEqual(result, int(final[::-1], 2))

    def test_separate_operands(self):
        for b, c in product(range(2), repeat=2):
            x, y = [pulse.deck(b, c, h, "01") for h in (0, 1)]
            self.assertEqual((x.left, x.right), ("0", "0"))
            self.assertEqual(x.start, 1-(pulse.PORT+234+2))
            changes = [x.start+i for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v]
            self.assertEqual(changes, [-9])
            a = pulse.board(b, c, "01")
            for j, z in ((38, pulse.board(1-b, c, "01")), (39, pulse.board(b, 1-c, "01"))):
                self.assertEqual([i for i, (u, v) in enumerate(zip(a, z)) if u != v], [j])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full physical row")
    def test_all_eight_releases_and_edits(self):
        for b, c, h in product(range(2), repeat=3):
            for flip in (None, "b", "c"):
                with self.subTest(b=b, c=c, h=h, flip=flip):
                    engine, out = pulse.replay(b, c, h, "01000111", flip=flip)
                    self.assertNotEqual(engine, "python")
                    self.assertEqual(out.registers,
                                     ((0, f"{1-b}{c}{1-c}{c}"),
                                      (1, f"{1-b}{c}01"), (2, f"{b}{c}10")))
                    v = (c ^ (flip == "c")) ^ (h & (b ^ (flip == "b")))
                    self.assertEqual(out.contacts, f"{1-h}{v}{1-v}")
                    self.assertEqual((out.tick, out.marker, out.suffix), (196779, v, "01000111"))
                    self.assertTrue(out.trace.startswith(pulse.TRACES[v]))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full physical row")
    def test_and_receiver(self):
        for b, h in product(range(2), repeat=2):
            _, out = pulse.replay(b, 0, h, "", kind="and")
            self.assertEqual((out.tick, out.marker, out.suffix), (196758, b & h, ""))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for post-gate transfer")
    def test_switch_pin(self):
        for b, c, h in product(range(2), repeat=3):
            y = c ^ (b & h)
            for trial in (None, "y"):
                _, out = pulse.replay(b, c, h, "11001", kind="switch", flip=trial, stations=2)
                v = y ^ (trial is not None)
                self.assertEqual((out.tick, out.marker, out.suffix), (196760, v, "11001"))
                self.assertEqual(out.contacts[:2], f"{1-h}{y}")
                self.assertEqual(out.readings, str(v)*2)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pulse.board(0, 1, kind="and")
        with self.assertRaises(ValueError):
            pulse.deck(0, 1, 2)
        with self.assertRaises(ValueError):
            pulse.board(0, 0, "01x")


if __name__ == "__main__":
    unittest.main()
