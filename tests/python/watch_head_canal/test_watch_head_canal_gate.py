from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, WALL, WRITE, install
from research.watch_head_canal.gate.watch_head_canal_gate import (
    FALSE_PACKET, KEY, PIN_TIME, Comparison, gate, replay, restart,
)


class CanalGate(TestCase):
    def test_open_and_closed(self):
        gate()
        for n in (0, 1, 3, 13):
            for v in (0, 1):
                for suffix in ("0", "1", "1010", "01011011"):
                    x = Row(f"{KEY ^ (v << 3):019b}"[::-1], 41*n+1, WALL, suffix)
                    _, rows = sample(x, [(t, 0, 2) for t in range(120+129*n)], "python")
                    self.assertEqual(next((t for t, w in enumerate(rows) if w == "01"), None),
                                     11+129*n if v == 0 else None)

    def test_histories(self):
        for n in (0, 1, 3, 13):
            for h in (Comparison(False, 0, 0, 1142, PACKET, 1142+129*n, None),
                      Comparison(False, 0, 1, None, None, None, 1131),
                      Comparison(True, 1, 1, None, None, None, 1144),
                      Comparison(True, 1, 0, 1142, FALSE_PACKET, 1142 if not n else None, 1325)):
                actual = replay(n, h.sender_flipped, h.supplied_pin, "python")[1]
                self.assertEqual(actual, h)

    def test_restart(self):
        for n in (0, 3, 13):
            x = install(n, "1")
            b = 41*n
            for corrected in (False, True):
                y = restart(n, corrected, "python")
                probe = [(t, b-545, 2000) for t in (0, 11, 13, 194, 256)]
                full = [(t+PIN_TIME, s, w) for t, s, w in probe]
                _, expected = sample(x, full, "python",
                                     flip=(WRITE, b+248) if corrected else None)
                self.assertEqual(sample(y, probe, "python")[1], expected)

    @skipUnless(EXE.is_file(), "native replay")
    def test_independent_backends(self):
        for n in (0, 1, 13):
            for corrected in (False, True):
                for pin in (0, 1):
                    args = n, corrected, pin
                    baseline = replay(*args, backend="python")[1]
                    self.assertEqual(replay(*args, backend="scalar")[1], baseline)
                    self.assertEqual(replay(*args)[1], baseline)

    def test_domain(self):
        for args in ((-1, False, 1), (0, True, 3)):
            with self.assertRaises(ValueError):
                replay(*args)
