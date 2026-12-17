import unittest
from collections import deque
from random import Random

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.track_lyric.overview import track_lyric as lyric


class Lyric(unittest.TestCase):
    def test_slots(self):
        for r in range(10):
            first, gate, last = lyric.background(r)
            self.assertLess(first, gate)
            self.assertLess(gate, last)
            self.assertLess(last, lyric.background(r+1)[0])
            self.assertEqual([p.tick() % 7 for p in (first, gate, last)], [6, 5, 1])
            for n in (1, 8, 10, 11):
                for delay in (0, 5, 16):
                    z = lyric.body("1"*n)+1
                    event = lyric.Date(r, 16*z+delay, 5)
                    self.assertEqual(event.tick() % 7, 3)
                    self.assertLess(first.tick(), event.tick())
                    self.assertLess(event.tick(), last.tick())
                    self.assertEqual(event.tick() < gate.tick(), n <= 10)
                    pickup = event.tick(69108)
                    self.assertEqual(pickup+448, event.tick(69556))
                    self.assertEqual(pickup+429+lyric.MARK, event.tick(70515))

    def test_unconditional(self):
        for k in (0, 1, 16):
            p = lyric.latch("010")
            pulses = list(lyric.intervals(p, lyric.encode("0"), k, lambda _: None))
            self.assertTrue(all(events == lyric.background(i)
                                for i, (_, events) in enumerate(pulses)))

    def test_reference(self):
        active = lyric.contacts()
        rng = Random(98273)
        for word in words(4):
            if not word:
                continue
            queue = deque(lyric.encode(word))
            p = lyric.latch("010")
            delays = [rng.choice([None, None, 0, 1, 4, 9, 16]) for _ in range(251)]
            retained, hits = lyric.check("010", word, len(delays), active, delays.__getitem__)
            self.assertEqual(retained, sum(x is not None for x in delays))
            expected = []
            for k, delay in enumerate(delays):
                if delay is not None and len(queue) <= 10:
                    expected.extend((k, k))
                if queue.popleft() == "1":
                    queue.extend(p.rules[k % 8])
            self.assertEqual([k for k, _ in hits], expected)

    def test_sparse(self):
        active = lyric.contacts()
        keep = lyric.spare(500, lambda i: i)
        self.assertEqual(keep, set(range(0, 500, 41)))
        for word, answer in (("00000", [410, 410]), ("00100", [])):
            kept, hits = lyric.check("010", word, 500, active,
                                     lambda k: 16 if k in keep else None)
            self.assertEqual(kept, 13)
            self.assertEqual([k for k, _ in hits], answer)
            self.assertEqual(lyric.check("010", word, 500, active, lambda _: None), (0, []))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_raw(self):
        self.assertEqual(lyric.contacts(True), lyric.contacts())
        self.assertEqual(lyric.contacts(True, "scalar"), lyric.contacts())

    def test_bounds(self):
        with self.assertRaises(ValueError):
            lyric.check("010", "", 20, lyric.contacts())
        with self.assertRaises(ValueError):
            lyric.check("010", "0", 3, lyric.contacts(), lambda _: 17)
        with self.assertRaises(ValueError):
            lyric.background(1000)[0].tick()


if __name__ == "__main__":
    unittest.main()
