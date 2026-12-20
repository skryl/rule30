"""One common physical tape per two-bit register transformation."""

import itertools
import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Certificate(unittest.TestCase):
    def test_reproducible(self):
        root = REPO_ROOT / "Rule30"
        self.assertEqual(wheel.lean(), (root / "GridRevisitPhaseWheelCheck.lean").read_text())
        self.assertIn(hex(wheel.compiler()), (root / "GridRevisitPhaseWheelCompiler.lean").read_text())
        launch = (root / "GridRevisitPhaseWheelInput.lean").read_text()
        for i in range(4):
            self.assertIn(hex(wheel.cap(i)), launch)

    def test_all_functions(self):
        table = wheel.compiler()
        for values in itertools.product(range(4), repeat=4):
            k = sum(v*4**j for j, v in enumerate(values))
            n = (table >> (13*k)) % 8192
            code = "".join("+rm"[(n//3**j)%3] for j in range(8))
            self.assertEqual(wheel.library()[values], code)
            for i in range(4):
                state = i
                for op in code:
                    state = wheel.transition(state, op)
                self.assertEqual(state, values[i])

    def test_errors(self):
        with self.assertRaises(ValueError):
            wheel.install(4, 0)
        with self.assertRaises(ValueError):
            wheel.install(1, -1)
        with self.assertRaises(ValueError):
            wheel.install(1, 1, program="q")
        with self.assertRaises(ValueError):
            wheel.install(1, 1, program="rm")


@unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs orbit_fast and hidden_tile_pin")
class Orbit(unittest.TestCase):
    def test_repeated_increment(self):
        for n in range(4):
            for i in range(4):
                result = wheel.replay(i, n, alarm=False)
                self.assertEqual(result.states, tuple((i+k)%4 for k in range(n+1)))
                self.assertEqual(result.signal, int((i+n)%4 == 1))

    def test_common_west(self):
        program = "mr+"
        data, dock = wheel.install(0, 3, program=program, alarm=False)
        j = wheel.origin(dock.deadline, 3)
        self.assertEqual(j-data.start, len(data.data)-122)
        for i in range(1, 4):
            other, date = wheel.install(i, 3, program=program, alarm=False)
            self.assertEqual((other.start, date), (data.start, dock))
            self.assertEqual(other.data[:-122], data.data[:-122])

    def test_compiled(self):
        for values in ((0, 2, 1, 3), (0, 1, 3, 2), (0, 0, 2, 2), (0, 1, 1, 0)):
            program = wheel.library()[values]
            for i in range(4):
                result = wheel.replay(i, 8, program=program, alarm=False)
                self.assertEqual(result.states[-1], values[i])
                self.assertEqual(result.signal, int(values[i] == 1))
                self.assertEqual(result.date, 2079408)


if __name__ == "__main__":
    unittest.main()
