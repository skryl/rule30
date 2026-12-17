import itertools
import unittest
from unittest.mock import patch

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp.drum_east_lamp import COPY, literal_program, replay, stock
from research.drum.east_lamp_archive.drum_east_lamp_archive import archive, decode, diagnostic, needed
from research.general.orbits.orbits import EXE


class ArchiveTests(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            decode("101", -1)
        with self.assertRaises(ValueError):
            decode("x", 0)
        with self.assertRaises(ValueError):
            literal_program("1", controlled=True, archive=True)
        with self.assertRaises(ValueError):
            needed("02")

    def test_inverse(self):
        for a, b in itertools.product(range(2), repeat=2):
            for word in itertools.product("01", repeat=6):
                values = "".join(word)
                inputs = needed(values, a, b)
                history = [a, b]
                for bit in map(int, inputs):
                    history.append(bit ^ (history[-2] & history[-1]))
                self.assertEqual("".join(map(str, history[2:])), values)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_sparse(self):
        self.assertEqual(archive("01011")[1:], ("PpPpQ", 55076, "0000101", "01011", "1110011"))
        for tick in (0, 45017):
            result = archive(needed("110", 1, 0), 1, 0, tick, waits=(1, 0, 2), right="1001")
            self.assertEqual(result[-1], "10110")
            self.assertEqual(len(result[3]), 5)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_one_trial_per_archived_bit(self):
        with patch("research.drum.east_lamp.drum_east_lamp.stock", wraps=stock) as count:
            self.assertEqual(decode("0000101", 55076), ("01011", "1110011"))
        self.assertEqual(count.call_count, 5)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_archive_edit(self):
        self.assertEqual(diagnostic("010")[1:],
                         ((28665, -6961), 62996, ("010", "11100"), ("011", "11101")))
        _, _, _, seen, changed = diagnostic("101", 0, 1, (1, 2, 0), right="10110")
        self.assertEqual((seen[0], changed[0]), ("101", "100"))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_inputs_and_pin_changes(self):
        for a, b, code, flip in itertools.product(range(2), range(2), "PQpq", range(2)):
            with self.subTest(a=a, b=b, code=code, flip=flip):
                _, lamps, ports, states = replay(a, b, 3, program=(code, COPY, COPY),
                                                 pins=(0,) if flip else (), right="1010")
                v = (code in "Qp") ^ flip ^ (a & b)
                self.assertEqual((states[1], lamps, ports[0]), ((b, v), f"{a}{b}{v}", str(v)))


if __name__ == "__main__":
    unittest.main()
