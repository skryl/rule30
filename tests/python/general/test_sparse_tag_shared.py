"""Reader and detector checks for the shared operands."""

from unittest import TestCase, skipUnless

from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.general.sparse_tag.sparse_tag import source
from research.general.sparse_tag_shared.sparse_tag_shared import address, age, edge, encode, observe, plan, prediction, replay, room, top


class SharedTest(TestCase):
    def test_queries(self):
        for w in words(11):
            jobs = plan(w)
            first, threshold = jobs[0]
            self.assertEqual(len(first), room(len(w)))
            self.assertEqual(first.count("1") < threshold, "1" in w[3::14])
            self.assertEqual(prediction(jobs)[0] is not None, source(w).mark is not None)

    def test_clock(self):
        for n in (0, 1, 4, 7, 14, 32, 33, 64, 8000, 8193, 10**8):
            self.assertEqual(age(n, 0), 0)
            self.assertGreaterEqual(room(n), 2*n)
            self.assertGreaterEqual(top(n), 0)
            self.assertEqual(edge(n)-top(n), 2*n+1)
            self.assertLess(age(n, n.bit_length()+2), 3944*room(n))
            for i in range(min(8, n)):
                self.assertLess(address(n, i), top(n))
                if i:
                    self.assertEqual(address(n, i-1)-address(n, i), 8280)


    @skipUnless(PIN.is_file(), "build hidden_tile_pin for large operands")
    def test_edge_has_no_bits_of_input(self):
        w = "01"
        row = encode(w)
        alt = encode("11")
        n = len(w)
        self.assertEqual(row.data[top(n)-row.start:], alt.data[top(n)-alt.start:])
        lo = address(n, n-1)
        radius = 100000*(edge(n)+2)
        v = row.data[lo-row.start:]
        self.assertEqual(observe(v, lo, radius).word, w)
        self.assertIsNone(observe(v[1:], lo+1, radius))
        self.assertIsNone(observe(v, lo, 99999))
        # Direct edit of one observed cell changes just that decoded operand.
        i = address(n, 0)-lo
        changed = v[:i]+"0"+v[i+1:]
        self.assertEqual(observe(changed, lo, radius).word, "11")

    @skipUnless(PIN.is_file() and EXE.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_real_rows(self):
        for w, d, tape, alarm in (("01", 1, "0100000", 275800), ("0000", 2, "", None)):
            _, actual, tick = replay(w, d)
            self.assertEqual((actual.word, actual.tape, actual.elapsed), (w, tape, 12*d))
            self.assertEqual(tick, alarm)
