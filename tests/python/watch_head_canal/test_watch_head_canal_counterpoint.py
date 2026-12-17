import re
import unittest
from pathlib import Path

from research.watch_head_canal.overview.watch_head_canal import verify_safe
from research.watch_head_canal.counterpoint.watch_head_canal_counterpoint import (
    EXPECTED, RACE, WORDS, base, check_all, diagnostic, install, replay, tapes, walk,
)


class CounterpointTests(unittest.TestCase):
    def test_installation(self):
        path = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalCounterpointField.lean"
        self.assertEqual(base(), int(re.search(r"base : Nat :=\s*(0x\w+)", path.read_text())[1], 16))
        self.assertEqual(install("10") ^ install("00"), 1 << 3930)
        self.assertEqual(install("11") ^ install("10"), 1 << 3928)
        for w in WORDS:
            self.assertEqual(install(w).bit_length(), 3937)
        for w in ("10", "11"):
            z = install(w)
            for t, j in ((42, 3970), (550, 4468)):
                self.assertEqual(walk(z, t) >> (j-1-t) & 1, 1)

    def test_raw(self):
        verify_safe()
        for n in (0, 1, 13):
            for w, tick in zip(WORDS, (None, 13363, 14585, None), strict=True):
                self.assertEqual(replay(n, w), tick and tick+129*n)
        self.assertEqual(tapes("10")[2], (94, (4022, 4015), "01"))
        self.assertEqual(tapes("10")[-1], (550, (4468,), "1"))
        self.assertEqual(tapes("01")[-1], (42, (3970,), "1"))

    def test_diagnostics(self):
        check_all()
        self.assertEqual(diagnostic("10", RACE, "11"), EXPECTED["10"])
        self.assertEqual(diagnostic("11", RACE, "01").first_loss(0), 12674)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(-1, "10")
        with self.assertRaises(ValueError):
            install("110")
        with self.assertRaises(ValueError):
            diagnostic("11", RACE, "1")
        with self.assertRaises(ValueError):
            tapes("11")


if __name__ == "__main__":
    unittest.main()
