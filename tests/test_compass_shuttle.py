from itertools import product
from unittest import TestCase

from research.compass.ring import compass_ring as ring
from research.compass.shuttle.compass_shuttle import Observer, bank, half, position, replay
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import P


class TestCompassShuttle(TestCase):
    def test_velocity(self):
        for a, b in ((0, 1), (3, 8), (123, 137), (269, 406)):
            for t in range(2*b+2):
                self.assertEqual(position(a, b, t+1)-position(a, b, t), -1 if a <= t < a+b else 1)
            self.assertTrue(all(position(a, b, t) < 0 for t in range(a+b, 2*b)))
            self.assertEqual(position(a, b, 2*b), 0)

    def test_count(self):
        for length in range(1, 9):
            for bits in product("01", repeat=length):
                v = "".join(bits)
                self.assertGreater(half(v), 6)
                for b in ("0", "1"):
                    self.assertEqual(2*half(v), ring.body(b+v)-ring.body(b))

    def test_history_bound(self):
        for n in range(9):
            positions = set()
            for letters in product("01", repeat=n):
                word = "".join(letters)+"1"
                k = n+1
                a = 208*16**k-ring.launch(1, word)
                b = half("0")*16**k
                self.assertTrue(0 < a < b)
                self.assertEqual(ring.launch(1, word)+2*b, ring.launch(1, word+"0"))
                positions.add(a-b)
            self.assertEqual(len(positions), 2**n)

    def test_sweep(self):
        p = Program(("0", "", ""))
        for w, turns in (("10", (2592, 781344)), ("11", (1760, 780512))):
            t = P*ring.launch(0, w)+1
            obs = Observer(ring.clipped(ring.BASE, t, 80), bank(p), 80)
            event = obs.observe()
            self.assertEqual(event.turns, turns)
            self.assertEqual(event.count, 1521)
            self.assertEqual(event.end-event.popped, 1557504)
            self.assertEqual(obs.cursor, 0)
            self.assertEqual(len(obs.cache), 1)
            self.assertEqual(obs.launch(obs.tick).bit, w[1])

    def test_fresh(self):
        _, events = replay(Program(("1", "", "")), "1", 3)
        self.assertEqual([e.head.bit for e in events], ["1", "1", None])
        self.assertEqual([e.end for e in events], [98400, 99936, 99936])
        self.assertTrue(all(not e.turns for e in events))

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            bank(Program(("1",)))
        with self.assertRaises(ValueError):
            replay(ring.PILOT, "1", steps=0)
