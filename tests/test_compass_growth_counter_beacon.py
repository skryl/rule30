import itertools
import unittest
from unittest.mock import patch

from research.compass_growth.counter_beacon.compass_growth_counter_beacon import State, install, observe, pack, unpack
from research.compass_growth.counter_stored.compass_growth_counter_stored import Probe
from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import Row


TABLE = (("decX", 1, 4), ("incY", 0), ("decY", 3, 4), ("incX", 2), ("halt",))


class BeaconTests(unittest.TestCase):
    def test_all_opcodes_and_delays(self):
        for pc, x, y, t in itertools.product(range(5), range(3), range(3), (0, 1, 7, 36)):
            c = State(pc, x, y)
            with patch.object(State, "step", side_effect=AssertionError("consulted source")):
                word = pack(TABLE, c, t)
                self.assertEqual(unpack(word), (TABLE, c, t))
                seed = install(word)
                report = observe(seed.probe())
            self.assertEqual(report.table, TABLE)
            self.assertEqual((report.gate.state, report.gate.target), (c, c.step(TABLE)))
            active = y if pc in (1, 2) else x
            stop = t+1+2*active
            self.assertEqual(seed.trace(stop), "0"*stop+"1")
            if pc in (0, 2):
                self.assertEqual(seed.right+1+report.gate.port, t)
                self.assertEqual(report.gate.bit, int(active == 0))
                alt = observe(seed.probe(t))
                self.assertEqual((alt.table, alt.gate.state), (TABLE, c))
                self.assertNotEqual(alt.gate.target.pc, report.gate.target.pc)
                self.assertEqual(alt.gate.bit, 1-report.gate.bit)
                self.assertEqual(seed.trace(t+1, t), "0"*(t+1)+str(alt.gate.bit))
                self.assertEqual(alt.gate.target, State(
                    TABLE[pc][1+alt.gate.bit],
                    max(0, x-int(pc == 0 and not alt.gate.bit)),
                    max(0, y-int(pc == 2 and not alt.gate.bit))))

    def test_complete_patch_and_post(self):
        table = (("decY", 0, 0),)
        for t in (0, 8):
            seed = install(pack(table, State(0, 0, 0), t))
            full = seed.full()
            self.assertEqual(full.data.count("1"), 4)
            self.assertEqual(tuple(full[j] for j in seed.occupied), (1, 1, 1, 1))
            self.assertEqual(seed.trace(t+1), "".join(str(z[0]) for z in full.cone(0, 0, t+1)))
            bits = evolve(int(full.data[::-1], 2) << 2, 1)
            for edit in (None, t):
                post = bits ^ (0 if edit is None else 1 << (edit+1-full.start))
                row = Row(f"{post:b}"[::-1], full.start-1)
                measured = Probe.capture(row)
                self.assertEqual(observe(measured), observe(seed.probe(edit)))
                trace = "".join(str(z[0]) for z in row.cone(0, 0, t))
                self.assertEqual(seed.trace(t+1, edit), "0"+trace)

    def test_sparse_large_registers_and_prior(self):
        for table, c, t in (((("decX", 0, 0),), State(0, 0, 0), 511),
                            (TABLE, State(2, 28, 45), 23),
                            (TABLE, State(0, 0, 71), 19)):
            seed = install(pack(table, c, t))
            self.assertGreater(seed.right-seed.left, 10**10)
            with self.assertRaises(ValueError):
                seed.full()
            self.assertEqual(observe(seed.probe()).gate.target, c.step(table))
            self.assertEqual(seed.trace(seed.marker), "0"*seed.marker+"1")
            self.assertEqual(seed.trace(t+1, t)[-1], str(observe(seed.probe(t)).gate.bit))

    def test_reject_invalid_records(self):
        for word in ("", "0", "1", "101", "abc"):
            with self.assertRaises(ValueError):
                unpack(word)
        with self.assertRaises(ValueError):
            pack(TABLE, State(0, 0, 0), -1)


if __name__ == "__main__":
    unittest.main()
