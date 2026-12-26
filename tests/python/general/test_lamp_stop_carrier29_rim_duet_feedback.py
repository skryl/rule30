from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_feedback as feedback
from research.general.orbits.orbits import EXE
from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


def program(word):
    return feedback.Block(1, "".join(b+"+" for b in word)), feedback.Block(2, "1+")


class DuetFeedback(TestCase):
    def test_phase(self):
        for m in range(41):
            for k in range(8):
                n, t = feedback.dimensions(m, program("1"*k))
                r = feedback.pads(n, t)
                self.assertTrue(0 <= r <= 34)
                shift = n+715*r+10+feedback.dock.port(t+488*r)-(t+488*r)
                self.assertEqual(shift % 35, 0)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_two_positive_counts(self):
        x = feedback.observe("", program("1100"))
        y = feedback.observe("", program("1010"))
        self.assertEqual((x.counts, x.test), ((0, 1, 1), (0, 0, 1)))
        self.assertEqual((y.counts, y.test), ((0, 2, 0), (0, 1, 0)))
        self.assertEqual((x.markers[0][-1][1], y.markers[0][-1][1]), (0, 0))
        self.assertEqual((x.markers[1][1], y.markers[1][1]), ((0, 1), (0, 0)))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_periodic_supply(self):
        for b in (0, 1):
            self.assertEqual(feedback.toggle(b, 3)[1], ("010", "101")[b])

    @skipUnless(EXE.is_file() and PIN.is_file() and environ.get("RULE30_FEEDBACK_DOCK") == "1",
                "set RULE30_FEEDBACK_DOCK=1 for the large stationary alarms")
    def test_alarm(self):
        for bits, hits in (("1100", ()), ("1010", (2057977,))):
            output = feedback.observe("", program(bits), alarm=True)
            self.assertEqual(output.date, 2057977)
            self.assertEqual(output.hits, hits)


if __name__ == "__main__":
    main()
