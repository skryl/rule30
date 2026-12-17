from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words
from research.track_pair_read.overview.track_pair_read import written
from research.track_pair_read.overview.track_pair_read_serial import mark, panel, proposal
from research.track_quorum.fast.track_quorum_fast import block, calibrate, deadline, label, ray, replay, sieve


class TestFast(TestCase):
    def test_sieve_independent_of_header(self):
        for k in range(4):
            half = 1 << k
            for bits in product((0, 1), repeat=half):
                f = bytes(bits + tuple(1-b for b in bits))
                for target in range(len(f)):
                    dates = sieve(f, target)
                    self.assertLessEqual(len(dates), k+1)
                    self.assertEqual([s for s in range(len(f))
                                      if all(not f[(s+d) % len(f)] for d in dates)], [target])
        for f in (b"", bytes([0, 0]), bytes([0, 1, 0])):
            with self.assertRaises(ValueError):
                sieve(f, 0)

    def test_all_phases(self):
        for p in (Program(("",)), Program(("0",)), Program(("1",)), Program(("", ""))):
            for j in (0, 3, 6, 9):
                tape = calibrate(p, j)
                n = 1 << (j+3)
                self.assertEqual(len(tape.trace), n)
                self.assertEqual(tape.trace.count(1), n//2)
                self.assertLessEqual(len(tape.dates), j+3)
                self.assertEqual(len(set(tape.dates)), len(tape.dates))
                self.assertEqual([s for s in range(n) if not any(
                    tape.trace[(s+d) % n] for d in tape.dates)], [1 << j])

    def test_clock(self):
        for p in (Program(("",)), Program(("0",)), Program(("1", "0"))):
            for z in words(4):
                h = proposal(z)
                b = block(p, z)
                if len(written(p, h)) > len(h):
                    self.assertIsNone(b)
                    continue
                self.assertEqual((label(b.first), label(b.last)), (z, z))
                self.assertEqual((b.first % 3, b.last % 3), (0, 2))
                self.assertEqual((ray(p, b.first), ray(p, b.last)), (-2, -2))
                self.assertLess(b.last, 48*mark(z)**4)
                self.assertLessEqual(len(b.dates), 3*len(h)+3)
                for t in b.dates:
                    self.assertTrue(b.first < t < b.last)
                    self.assertEqual(t % 3, 1)
                    self.assertEqual(ray(p, t), b.ray)
                # Compare against complete cyclic tag histories independently.
                tape = calibrate(p, 3*len(h))
                for word in words(4):
                    index = body(word)+1
                    ok = all(not tape.trace[(index+t) % len(tape.trace)] for t in b.dates)
                    self.assertEqual(ok, h == word+written(p, h))

    def test_unclipped_cones(self):
        p = Program(("",))
        stop = 60
        for w in ("", "0", "1", "01"):
            row = encode(p, w, "python")
            path = [(panel(p).P*t, panel(p).P*t+ray(p, t), 1) for t in range(stop)]
            _, expected = sample(row, path, "python")
            self.assertEqual([a for a, _ in replay(p, row, stop)], [b == "1" for b in expected])

    def test_replay(self):
        for rule, word, steps, first in [
            ("", "", 0, 47),
            ("", "0", 1, 7871),
            ("", "1", 1, 10943),
            ("0", "1", 1, None),
            ("1", "1", 1, None),
            ("0", "1", 2, 136703),
        ]:
            p = Program((rule,))
            row = encode(p, word, "python")
            hit = next((t for t, (_, fire) in enumerate(replay(p, row, deadline(steps)))
                        if fire), None)
            self.assertEqual(hit, first)
            self.assertEqual(hit is not None, any(not tape for _, tape in p.states(word, steps)))
        with self.assertRaises(ValueError):
            next(replay(p, Row("1", right="1"), 12))
