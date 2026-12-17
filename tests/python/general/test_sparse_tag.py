from itertools import product
from unittest import TestCase, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.rule30.rule30 import words
from research.general.sparse_tag.sparse_tag import deadline, encode, fields, packets, replay, source, write


class SparseTagTest(TestCase):
    def check(self, word):
        # The direct interpreter stops only on an actual mark, exhaustion
        # or a repeated (phase, full queue) pair.
        observed = source(word)
        tests = fields(word)
        data = packets(word)
        if observed.mark is not None:
            self.assertLess(observed.mark, deadline(len(word)))
        self.assertLessEqual(len(data), (4*len(word)+1)**2)
        self.assertEqual(len(data), sum(len(s)**2 for s in tests))
        self.assertEqual(2*data.count("1") < len(data), observed.mark is not None)
        self.assertEqual(observed.mark is not None, any(2*x.count("1") != len(x) for x in tests))
        return observed

    def test_all_short_inputs(self):
        for w in words(14):
            self.check(w)

    def test_all_boundaries(self):
        # Generate every possible sequence through five letters and
        # start it in each of the fourteen phases.
        for n in range(6):
            for line in product("UDE", repeat=n):
                tape = write(line)
                for j in range(14):
                    obs = self.check(tape+"0"*j)
                    if j % 7:
                        self.assertLessEqual(len(obs.rounds), 3)

    def test_nonregular_slice(self):
        for m, n in product(range(12), repeat=2):
            q = write("U"*m+"D"+"U"*n+"E")
            observed = self.check(q)
            self.assertEqual(observed.mark is not None, m != n)
            if m == n:
                self.assertEqual(observed.end, "cycle")

    def test_split_and_multiple(self):
        for x in ("EU", "UDDEUD", "DEDE", "UUUDUUUEDUE", "EEDDUDU"):
            self.check(write(x))
        self.assertEqual(source(write("DUUEU")).end, "cycle")
        self.assertEqual(source(write("DUUUDEU")).end, "cycle")


    def test_delayed_mark(self):
        tape = write("D"+"U"*64+"E")
        result = self.check(tape)
        self.assertEqual(len(result.rounds), 8)
        self.assertGreater(result.mark, len(tape))

    @skipUnless(PIN.is_file(), "make hidden_tile_pin for packet tests")
    def test_orbits(self):
        for w, j, t in (("", None, None), ("01", 3, 29784), ("0000", None, None),
                        ("0001", 3, 29784)):
            trace, _, result = replay(w)
            self.assertEqual(trace.mark, j)
            self.assertEqual(next(iter(result.hits), None), t)

    def test_invalid(self):
        for w in ("x", "1102", "01 "):
            with self.assertRaises(ValueError):
                encode(w)
            with self.assertRaises(ValueError):
                source(w)
