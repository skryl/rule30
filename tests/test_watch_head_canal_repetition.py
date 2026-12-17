from pathlib import Path
from subprocess import check_output
import unittest

from research.watch_head_canal.repetition.watch_head_canal_repetition import FRAME, LIMIT, closed, install, replay


class RepetitionTests(unittest.TestCase):
    def test_unchanged_frame(self):
        original = install("000", 0)
        for m in range(8):
            bits = f"{m:03b}"
            row = install(bits, 0)
            self.assertEqual(row.data[43:46], bits)
            self.assertEqual(row.data[:43]+row.data[46:],
                             original.data[:43]+original.data[46:])
        self.assertEqual(int(original.data[41:57][::-1], 2), FRAME)
        self.assertEqual(len(original.data), LIMIT)

    def test_all_triples(self):
        for n in (0, 2, 9):
            for v in range(8):
                bits = f"{v:03b}"
                _, raw = replay(bits, n)
                if bits.count("1") >= 2:
                    self.assertEqual(raw.missing_high, 131+129*n)
                    self.assertEqual(raw.arrivals, tuple(130+129*k for k in range(n+1)))
                else:
                    self.assertIsNone(raw.missing_high)
                    self.assertTrue(raw.locked)

    def test_fresh_noise(self):
        changes = [(t, 82+LIMIT+1+t%5) for t in range(401)]
        for bits in ("010", "101"):
            self.assertEqual(replay(bits, 2)[1], replay(
                bits, 2, tail="101110", edits=changes, backend="python")[1])

    def test_limits(self):
        self.assertEqual(len(closed()), 12)
        self.assertIsNotNone(replay("110")[1].missing_high)
        self.assertIsNone(replay("100")[1].missing_high)
        for bits, n in [("11", 2), ("100", -1), ("10a", 1)]:
            with self.assertRaises(ValueError):
                install(bits, n)
        with self.assertRaises(ValueError):
            replay("101", 0, edits=[(1, LIMIT)])

    @unittest.skipUnless(Path("repetition_search").is_file(), "make repetition_search")
    def test_search(self):
        for backend in ("scalar", "auto"):
            answer = check_output(["./repetition_search", backend], text=True)
            self.assertEqual(answer.splitlines()[0],
                             "data=+44..+46 quiet=0x9861 send=0x987d")
            self.assertIn("65536 headers, 1 repetition code", answer)
