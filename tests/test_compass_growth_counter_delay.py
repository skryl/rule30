import unittest
from unittest.mock import patch

from research.compass_growth.counter_delay.compass_growth_counter_delay import Deferred, State, install, pack, padded, unpack
from research.compass_growth.counter_stored.compass_growth_counter_stored import Probe, tick
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class DelayTests(unittest.TestCase):
    def test_binary_records_and_padding(self):
        table = (("decX", 0, 1), ("incY", 1))
        c = State(0, 10003, 2000005)
        self.assertEqual(padded(table), table+(("halt",),))
        for n in (0, 31, 10**40):
            for bit in (0, 1):
                for time in (None, 0, 71, 10**22):
                    word = pack(table, c, n, bit, time)
                    self.assertEqual(unpack(word, time is not None),
                                     (padded(table), c, n, bit, time))
                    self.assertEqual(pack(padded(table), c, n, bit, time), word)
        for args in ((-1, 0, None), (1, 2, 0), (0, 0, -1)):
            with self.assertRaises(ValueError):
                pack(table, c, *args)
        with self.assertRaises(ValueError):
            pack((("incX", 2), ("halt",)), c, 0, 1)
        for word in ("", "0", "1011", "010001", "2"):
            with self.assertRaises(ValueError):
                unpack(word)

    def check_pair(self, op, c, n, time):
        table = (op,)
        with patch.object(State, "step", side_effect=AssertionError("consulted source")):
            rows = [install(pack(table, c, n, b, time), time is not None) for b in (0, 1)]
            visits = [list(row.visits()) for row in rows]
        a, b = rows
        self.assertEqual((a.width, a.position, a.ordinary), (b.width, b.position, b.ordinary))
        self.assertEqual(a.bits ^ b.bits, 1 << (a.depth+a.position) if time is None else 1)
        for bit, row in enumerate(rows):
            self.assertEqual(evolve(row.bits, row.period), row.bits)
            if time is not None:
                self.assertEqual(row.position, time)
                self.assertEqual(row.trace(), "0"*time+str(bit))
        for i, (first, second) in enumerate(zip(*visits, strict=True)):
            self.assertEqual((first.tick, first.read), (second.tick, second.read))
            self.assertEqual(first.read.table, table)
            self.assertEqual(first.read.gate.state, c)
            self.assertEqual(first.read.gate.alarm, op == ("halt",))
            c = c.step(table)
            self.assertEqual(first.read.gate.target, c)
            if i < n:
                self.assertEqual(first.remaining, second.remaining)
                self.assertIsInstance(first.remaining, int)
        fast = visits[a.ordinary][-1]
        slow = visits[1-a.ordinary][-1]
        self.assertLess(fast.remaining, 256*fast.probe.width)
        self.assertIsInstance(slow.remaining, Deferred)
        self.assertGreater(slow.remaining.power, slow.probe.width)
        return a.ordinary

    def test_interior_flip(self):
        for n in range(4):
            for op in (("incX", 0), ("incY", 0), ("halt",)):
                self.check_pair(op, State(0, 0, 0), n, None)
        for op in (("decX", 0, 0), ("decY", 0, 0)):
            self.check_pair(op, State(0, 1, 1), 2, None)

    def test_stationary_bit_both_polarities(self):
        observed = set()
        for time in (0, 1, 7, 19):
            for n in range(4):
                observed.add(self.check_pair(("decX", 0, 0), State(0, 1, 0), n, time))
        self.assertEqual(observed, {0, 1})

    def test_full_timer_patch_and_post(self):
        for b in (0, 1):
            row = install(pack((("incY", 0),), State(0, 0, 0), 0, b, 7), True)
            seed = row.timer_row()
            self.assertEqual(len(seed.data), row.width+1)
            self.assertEqual(seed[row.position], b)
            _, trace = sample(seed, [(i, 0, 1) for i in range(8)], "python")
            self.assertEqual("".join(trace), row.trace())
            # Add two blank low bits to retain the whole expanding front.
            post = Row(f"{evolve(int(seed.data[::-1], 2) << 2, 1):b}"[::-1], seed.start-1)
            measured = Probe.capture(post)
            visit, = row.visits()
            self.assertEqual(measured.width, visit.probe.width)
            self.assertEqual(tick(0, measured), (visit.remaining, visit.read))
            with self.assertRaises(ValueError):
                row.timer_row(limit=row.width-1)


if __name__ == "__main__":
    unittest.main()
