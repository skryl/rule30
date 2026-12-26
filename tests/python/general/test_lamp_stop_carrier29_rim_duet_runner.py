from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_runner as runner
from research.general.orbits.orbits import EXE


class DuetRunner(TestCase):
    def test_layout(self):
        commands = ("00", "11", "01", "00", "00", "00")
        ref = runner.board("", 0, "", 0, commands)
        for w, u in (("", "1100"), ("", "1010"), ("10", "")):
            x = runner.board(w, 1, u, 1, commands)
            self.assertEqual((x.left, x.right), (ref.left, ref.right))
            self.assertEqual((x.start-ref.start) % 3741, 0)
            self.assertEqual((x.start+len(x.data)-ref.start-len(ref.data)) % 35, 0)
        with self.assertRaises(ValueError):
            runner.board("", 0, "1", 0, commands[:2])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_header(self):
        for a, literal in product((0, 1), repeat=2):
            engine, bits = runner.walk(a, str(literal), extra=6)
            self.assertNotEqual(engine, "python")
            first = (1-a) & literal
            expected = str(a)+str(first)+(str(1-first)+str(first))*3
            self.assertEqual(bits, expected)

    @skipUnless(EXE.is_file() and environ.get("RULE30_RUNNER_WIDE") == "1",
                "set RULE30_RUNNER_WIDE=1 for both million-tick rows")
    def test_same_final_header(self):
        commands = ("00", "11", "01", "00", "00", "00")
        x = runner.observe("", 0, "1100", 0, commands)
        y = runner.observe("", 0, "1010", 0, commands)
        self.assertEqual(x[1:], ("01000", 1268354, 1, 1, 0))
        self.assertEqual(y[1:], ("01010", 1283318, 2, 0, 1))


if __name__ == "__main__":
    main()
