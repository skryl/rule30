import unittest

from research.copper_guard.harbor.copper_guard_harbor import LEFT
from research.copper_guard.harbor_port.copper_guard_harbor_port import CORE, GUIDE, HOLD, LOSS, WORD, lag, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class HarborPortTests(unittest.TestCase):
    def test_local(self):
        for q in range(64):
            prefix = f"{CORE | q << 47:053b}"[::-1]
            for tail in ("0", "1", "10011"):
                row = Row(prefix, 1, LEFT, tail)
                windows = [(t, 44, 4) for t in range(21)] + [(20, 1, 47)]
                _, values = sample(row, windows, "python")
                trace = "".join(s[3] for s in values[:-1])
                off = next((t for t, c in enumerate(trace) if c != GUIDE[t % 20]), None)
                self.assertEqual(off, lag(q))
                if q in HOLD:
                    self.assertEqual(values[-1], prefix[:47])
                if q in HOLD | LOSS:
                    i = "".join(s[0] for s in values[:-1]).find(WORD)
                    if q in HOLD:
                        self.assertEqual(i, -1)
                    else:
                        self.assertEqual(i + len(WORD) - 1, 20 if q == 34 else 8)

    def test_contacts(self):
        for b, c, k, q, a, d in (
            (0, 0, 819, 33, 16381, 16388),
            (1, 1, 814, 33, 16281, 16288),
            (0, 1, 823, 34, 16468, 16480),
            (1, 0, 902, 33, 18041, 18048),
        ):
            r = replay(b, flip=b != c)
            self.assertEqual((len(r.contacts)-1, r.contacts[-1]), (k, q))
            self.assertEqual((r.first47, r.first44), (a, d))
