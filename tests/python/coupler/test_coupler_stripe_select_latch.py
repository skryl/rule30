import unittest
from itertools import product
from research.coupler.stripe_select.coupler_stripe_select_latch import (
    PATTERNS, Put, act, prepare, replay, requests,
)
from research.general.orbits.orbits import EXE


class StripeLatchTests(unittest.TestCase):
    def test_each_instruction(self):
        for op, b, p in product(PATTERNS, range(2), range(2)):
            _, t, frames = replay([op, "keep"], b, p, tail="10111001", backend="python")
            self.assertEqual(t, 132)
            h, k = act(op, b, p)
            self.assertEqual(frames[:2], (f"{b}1", str(p)))
            self.assertEqual(frames[3:5], (f"{h}1", str(k)))

    def test_controlled_updates(self):
        ops = ["one", "toggle", "zero", "clear", "read", "one", "clear",
               "set", "zero", "toggle", "read"]
        self.assertEqual(len(prepare(ops)), 1+128*len(ops))
        for p in (0, 1):
            _, t, frames = replay(ops, 1, p)
            self.assertEqual(frames[14], f"{1-p}1")
            self.assertEqual(frames[-1], "11")
            self.assertEqual(t, 66*len(ops))

    def test_multiple_requests(self):
        for b in (0, 1):
            _, t, frames = replay(requests("10110"), b, sender=Put(0, 0), target=Put(0, 0))
            self.assertEqual(frames[0][0], "1")
            self.assertEqual(frames[0][2], str(b))
            self.assertEqual("".join(v[0] for v in frames[6:-1:6]), ("10110", "11111")[b])
            self.assertEqual(frames[-1], frames[0])
            self.assertEqual(t, 788)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast to check every neighboring pair")
    def test_pairs(self):
        for a, d in product(PATTERNS, repeat=2):
            tape = [a, d, "read"]
            for b, p in product(range(2), repeat=2):
                _, t, frames = replay(tape, b, p, tail="111001010")
                u, v = act(d, *act(a, b, p))
                self.assertEqual(frames[-1], f"{u|v}1")
                self.assertEqual(t, 198)

    def test_validation(self):
        with self.assertRaises(ValueError):
            prepare([])
        with self.assertRaises(ValueError):
            prepare(["save"], target=Put(0, 1))
        with self.assertRaises(ValueError):
            requests("1020")
