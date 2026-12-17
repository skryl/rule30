from itertools import product
from unittest import TestCase

from research.queue_dial.strike.queue_dial_strike import check_gate, experiment, survey, times
from research.queue_veto.front.queue_veto_front import train


class DialStrikeTest(TestCase):
    def test_gate(self):
        self.assertEqual(check_gate(), 32)

    def test_common_instant(self):
        for n in range(1, 6):
            labels = ["".join(x) for x in product("01", repeat=n)]
            schedules = [times(a) for a in labels]
            self.assertEqual(len({(t, r) for t, _, r in schedules}), 1)
            for label, (t, a, r) in zip(labels, schedules):
                self.assertEqual(t == a, label.count("1") % 2 == 0)
                self.assertGreater(r, a)

    def test_real_ranks(self):
        a = survey()
        self.assertEqual(a["0"][:2], (-22, (450560, 450560, 58573781)))
        self.assertEqual(a["1"][:2], (-28, (450560, 843776, 58573781)))

    def test_short_contacts(self):
        quiet, active = (None, None), (336, 337)
        # These four ranks are independently recomputed by --full.
        for label, pin in {"00": -50, "01": -39, "10": -53, "11": -49}.items():
            _, readings = experiment(label, pin, train(label))
            self.assertEqual(readings, (quiet, active) if label.count("1") == 1 else (active, quiet))
