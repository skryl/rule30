from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import unittest

from research.canal.climb_return.canal_climb_return import install, lean, replay


class TestClimbReturn(unittest.TestCase):
    def test_certificate(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "CanalClimbTransfer.lean"
        output = StringIO()
        with redirect_stdout(output):
            lean()
        self.assertEqual(source.read_text(), output.getvalue())

    def test_one_cell(self):
        for n in (0, 1, 3, 10, 41):
            a, b = install(n, False), install(n, True)
            self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
            self.assertEqual(a.data[:-1], b.data[:-1])
            self.assertEqual(len(a.data), 139*n+135)
            self.assertEqual((a.data[-1], b.data[-1]), ("0", "1"))

    def test_both_paths(self):
        for backend in ("auto", "python"):
            for n in (0, 1, 3):
                self.assertIsNone(replay(n, False, backend)[1])
                for tail in ("", "1", "1101011000"*20):
                    self.assertEqual(replay(n, True, backend, tail)[1], 403*n+350)
