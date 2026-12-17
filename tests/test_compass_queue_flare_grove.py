from itertools import product
from unittest import TestCase, skipUnless

from research.compass_queue.flare_grove.compass_queue_flare_grove import FRAME, TABLE, install, plan, replay, source
from research.general.orbits.orbits import EXE


class GroveTrials(TestCase):
    def test_generation_boundaries(self):
        self.assertEqual([plan(1 << i) for i in range(6)], [3, 13, 44, 137, 412, 1221])
        for w in ("1", "01", "1001", "00000000", "00110100"):
            tape = source(w)
            records = "".join(FRAME[int(b)] for b in w)
            n = 2*len(w)
            while not n % 2:
                q, tape = list(TABLE.states(tape, len(tape)))[-1]
                n = n//2*3
                self.assertEqual((q, tape), (0, "100"*n+records))
            self.assertEqual(n, 3**len(w).bit_length())

    def test_fixed_sites(self):
        for w in ("0", "01", "0010", "01110101"):
            n, row = plan(len(w)), install(w)
            for i in range(len(w)):
                v = w[:i]+str(int(w[i]) ^ 1)+w[i+1:]
                other = install(v)
                self.assertEqual((row.start, row.left, row.right),
                                 (other.start, other.left, other.right))
                j = 286*(n+i)+12+int(i > 0)
                self.assertEqual(row.data[:j], other.data[:j])
                self.assertNotEqual(row.data[j], other.data[j])
                self.assertEqual(row.data[j+1:], other.data[j+1:])

    def test_invalid(self):
        for word in ("", "111", "10000", "12", "AAAA"):
            with self.assertRaises(ValueError):
                source(word)
            with self.assertRaises(ValueError):
                install(word)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_real_detector(self):
        for width in (1, 2, 4):
            for data in product("01", repeat=width):
                w = "".join(data)
                r = replay(w, edits=(width < 4))
                if "1" in w:
                    k = plan(width)+w.index("1")
                    self.assertEqual((r.step, r.alarm, r.relay),
                                     (6*k+5, 24+572*k, 40+572*k))
                else:
                    self.assertEqual((r.step, r.alarm, r.relay), (None, None, None))
        r = replay("00000001")
        self.assertEqual((r.generation, r.step, r.alarm, r.relay),
                         (4, 869, 82392, 82408))
