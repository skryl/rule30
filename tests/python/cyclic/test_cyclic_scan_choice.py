import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_choice.cyclic_scan_choice import (
    WRITE, layout, lean, panel, parts, replay, seed, slots, source,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class ChoiceTest(unittest.TestCase):
    def test_source(self):
        for w in words(8):
            for b in "01":
                v = b+"".join(a+"0" for a in w)
                self.assertEqual(source(v), ("0"*int(b)+"10"*w.count("1"),
                                            b == "1" or "1" not in w))
        for v in ("", "11", "001", "12", "01110"):
            with self.assertRaises(ValueError):
                parts(v, True)

    def test_length_only(self):
        self.assertEqual([i for i in range(30) if panel(0)[i] != panel(1)[i]], [13])
        for m in range(1, 50):
            board = layout(m)
            self.assertEqual((board.release-26) % 26, 0)
            for prefix in (False, True):
                dates = [t+i*6 for t, k in slots(m, prefix) for i in range(k)]
                self.assertTrue(WRITE < min(dates) < board.stage)
                self.assertLess(max(dates), board.stage)
                self.assertEqual(dates, sorted(set(dates)))

    def test_certificate(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            lean()
        p = Path(__file__).resolve().parents[3]/"Rule30"/"CyclicScanChoicePath.lean"
        self.assertEqual(p.read_text(), buf.getvalue())

    def test_unpacked(self):
        for b in "01":
            z = replay(b, backend="python")
            self.assertEqual(z.first_low_pair, 8731-26*int(b))
            self.assertEqual([w for _, w, _ in z.commands], ["1", "10", "0", ""])
            e = replay(b, backend="python", edit="phase")
            self.assertEqual(e.first_low_pair, 8705+26*int(b))
            d = replay(b, backend="python", edit="data")
            self.assertEqual(d.first_low_pair, 8705 if int(b) else None)
        self.assertEqual(seed("1").start, 42)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_phase_changes_halt(self):
        for w, e, t in (("110", None, 458635), ("010", None, None),
                        ("010", "phase", 458635), ("000", None, 458661)):
            z = replay(w, edit=e)
            self.assertEqual((z.phase, z.data), (int(w[0]), int(w[1])))
            self.assertEqual(z.first_low_pair, t)
            self.assertEqual(z.read, "10"*int(w[1]))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_full_tape(self):
        z = replay("110", prefix=True)
        self.assertEqual((z.pending, z.read), ("010", "010"))
        self.assertEqual((z.board.stage, z.first_low_pair), (28807, 905211))


if __name__ == "__main__":
    unittest.main()
