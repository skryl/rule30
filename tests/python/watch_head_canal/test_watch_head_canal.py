from pathlib import Path
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import (
    CLOSED, HEAD, OPEN, PACKET, PROGRAM, WALL, crossing, install, lay, replay, verify_safe,
)


class Canal(TestCase):
    def test_medium(self):
        self.assertEqual(len(WALL), 533)
        self.assertEqual(HEAD, 55)
        verify_safe()
        row = install(0, "1")
        for n in (0, 3, 13):
            other = install(n, "1")
            self.assertEqual(other.start, 41*n+1)
            self.assertEqual((row.data, row.left, row.right),
                             (other.data, other.left, other.right))
            self.assertEqual(other.left, WALL)
            self.assertEqual(other.right, "0")
        self.assertEqual(list(PROGRAM.states("1", 3))[1], (1, "1"))

    def test_transfer_certificate(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "WatchHeadCanalTable.lean"
        data = path.read_text()
        entries = list(crossing())
        self.assertEqual(len(entries), 130)
        pos = 0
        for width, low, endings in entries:
            pattern = f"⟨{width},{hex(low)},[" + ",".join(map(str, endings)) + "]⟩"
            pos = data.index(pattern, pos)+len(pattern)

    def test_packets(self):
        n = 5
        _, actual = replay(n, "1", backend="python")
        self.assertEqual(actual.first, 1142+129*n)
        self.assertEqual(actual.arrivals, tuple(1142+129*i for i in range(n+1)))
        self.assertEqual(actual.sender, (196, 248+41*n))
        x = install(n, "1")
        for i, t in enumerate(actual.arrivals):
            _, windows = sample(x, [(k, 41*(n-i), 17) for k in range(t+1)], "python")
            self.assertFalse(any(w[:2] == "01" for w in windows[:-1]))
            self.assertEqual(int(windows[-1][::-1], 2), PACKET << 1)

    def test_negative_and_diagnostic(self):
        for n in (0, 1, 13):
            for w, edited, locked in (("", False, 260), ("0", False, 273), ("1", True, 1144)):
                _, actual = replay(n, w, edited, "python")
                self.assertEqual(actual.locked, locked)
                self.assertIsNone(actual.first)

    def test_single_bit_gate(self):
        self.assertEqual(OPEN ^ CLOSED, 8)
        for n in (0, 3, 14):
            for key in (OPEN, CLOSED):
                x = lay(n, key)
                for tail in ("0", "1", "01010101", "1000111010"):
                    y = Row(x.data, x.start, x.left, tail)
                    _, rows = sample(y, [(t, 0, 2) for t in range(130+129*n)], "python")
                    self.assertEqual(next((t for t, w in enumerate(rows) if w == "01"), None),
                                     11+129*n if key == OPEN else None)

    def test_domain(self):
        for word in ("00", "x", "11"):
            with self.assertRaises(ValueError):
                install(0, word)
        with self.assertRaises(ValueError):
            replay(1, "0", True)
        with self.assertRaises(ValueError):
            lay(-1, OPEN)

    @skipUnless(EXE.is_file(), "native replay")
    def test_independent_backends(self):
        for n in (0, 1, 13, 41):
            for w, edited in (("", False), ("0", False), ("1", False), ("1", True)):
                reference = replay(n, w, edited, "scalar")[1]
                self.assertEqual(replay(n, w, edited)[1], reference)
                if n < 14:
                    self.assertEqual(replay(n, w, edited, "python")[1], reference)
