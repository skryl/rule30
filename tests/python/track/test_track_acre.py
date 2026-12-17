import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program
from research.track.acre.check_plates import verify
from research.track.acre.track_acre import (
    READ, WRITE, compare, controls, early_flip, index, install,
    joint, payload, permutation, plates, ranks, reference, replay, sites, size, wires,
)
from research.track.signal.track_signal import encode, table


class AcreTests(unittest.TestCase):
    def test_static_geometry(self):
        self.assertEqual(tuple(map(len, WRITE)), (8, 8, 12, 12))
        self.assertEqual(len(set().union(*WRITE)), 40)
        self.assertEqual(len(set(READ)), 8)
        self.assertEqual([index(i) for i in range(3)], [1, 58, 97962])
        self.assertEqual([size(i) for i in range(4)], [2, 11, 74, 97984])
        self.assertEqual(sites(2), ((611424, 194, 611618), (595179, 11309, 606488)))
        self.assertEqual(controls("10"), "011"+"0"*56+"1"+"0"*14)
        self.assertEqual(payload("10"), "001000000")
        for w, i in (("11", 0), ("01", 0), ("01", 2), ("", 0)):
            with self.assertRaises(ValueError):
                replay(w, erase=i)

    def test_plate_certificates(self):
        self.assertEqual(len(set(verify())), 4)

    def test_simultaneous_geometry(self):
        for i, (p, t, z) in enumerate(sites(2)):
            x, extra_x, y, extra_y = plates(i, p)
            self.assertEqual(len(set(x+extra_x)), 16)
            self.assertEqual(len(set(y+extra_y)), 24)
            self.assertEqual({k for k, _ in x+extra_x}, {40})
            self.assertEqual({k for k, _ in y+extra_y}, {44})
            self.assertEqual(wires(i, p, "X"), (x[0], extra_x[1], x[1]))
            self.assertEqual(wires(i, p, "Y"), (extra_y[3], y[2], y[3]))
            self.assertEqual(z-t, p)
            expected = ((7, 6, 4, 5, 2, 3, 1, 0) if i == 0 else
                        (6, 7, 4, 5, 2, 3, 1, 0))
            self.assertEqual(tuple(int(permutation(i, f"{n:03b}"), 2) for n in range(8)),
                             expected)

    @unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "make preload_fast orbit_fast")
    def test_all_signal_assignments(self):
        self.assertEqual(ranks("01", "X"), (64, 64, 48))
        self.assertEqual(ranks("01", "Y"), (64, 64, 64))
        self.assertEqual(ranks("1", "X"), (8, 8, 6))
        self.assertEqual(ranks("1", "Y"), (8, 8, 8))
        self.assertEqual(joint("01", "X", ("011", "100")).y, ("101", "010"))
        self.assertEqual(joint("01", "Y", ("010", "101")).changed, ())
        with self.assertRaises(ValueError):
            joint("01", "X", ("111",))

    def test_zero_length(self):
        t = replay("", backend="python")
        self.assertEqual(t.records, ())
        self.assertEqual(t.tapes, ("", "", ""))
        self.assertEqual(t.release, 1)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "make preload_fast for the template sweep")
    def test_full_template_and_read_sweep(self):
        for m in (1, 2):
            for digits in product("01", repeat=m):
                w = "".join(digits)
                row = install(w)
                self.assertEqual(row, reference(w))
                self.assertEqual((row.start, len(row.left), row.right), (1, 533, "0"))
                self.assertEqual(len(row.data), 13556+8085*size(m))
                t = replay(w)
                expanded = w.replace("1", "11")
                self.assertEqual(t.tapes[0], encode(expanded))
                self.assertEqual(t.tapes[2], encode(expanded[::2]))
                self.assertEqual(t.delivered, w)
                self.assertEqual(t.release, int(len(expanded) % 2 == 0))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "make preload_fast for the diagnostic")
    def test_singleton(self):
        p, t, z = sites(2)[1]
        x, y = install("01"), install("00")
        windows = [(8, p+8, 1), (t, -t, 2*t+len(x.data)+1)]
        _, (a, b) = sample(x, windows)
        _, (c, d) = sample(y, windows)
        self.assertEqual((a, c), ("1", "0"))
        self.assertEqual([i-t for i, (r, s) in enumerate(zip(b, d)) if r != s], [z])
        original = replay("01")
        altered = replay("01", erase=1)
        self.assertEqual(altered.change, (t, z))
        self.assertEqual(original.tapes[:2], altered.tapes[:2])
        self.assertEqual((original.delivered, altered.delivered), ("01", "00"))
        self.assertEqual((original.tapes[2], altered.tapes[2]), (encode("01"), encode("0")))
        self.assertEqual((original.release, altered.release), (0, 1))
        with self.assertRaises(AssertionError):
            compare("01", original.tapes, 1)

    @unittest.skipUnless(INVERSE_EXE.is_file(), "make preload_fast for the diagnostic")
    def test_early_flip_limit(self):
        # The isolated early flip reaches its own port. It can damage
        # a later repeated copy or the ultimate gate.
        self.assertEqual(early_flip("11", 0), ("01", "00", "0"))
        self.assertEqual(early_flip("01", 1), ("00", "00", "0"))
        self.assertEqual(replay("01", erase=1).release, 1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_ticks(self):
        for w, edit, hit in (("11", None, 1918056), ("01", None, None), ("01", 1, 1918056)):
            result = replay(w, alarm=True, erase=edit)
            self.assertEqual((result.through, result.hit), (1918056, hit))

    def test_independent_source_verdicts(self):
        machine = Program(table("11"))
        for w, stops in (("11", True), ("01", False), ("10", True),
                         ("01101", True), ("00101", False)):
            states = list(machine.states(encode(payload(w)), 2048))
            self.assertEqual(not states[-1][1], stops)
            if not stops:
                self.assertIn(states[-1], states[:-1])
        # Counterexample to extending the parity detector to every word.
        self.assertEqual(len("10".replace("1", "11")) % 2, 1)


if __name__ == "__main__":
    unittest.main()
