import unittest

from research.flare.pin.flare_pin import place
from research.general.orbits.orbits import EXE
from research.penta.match.penta_match import CONTACT, HEAD, PANEL, replay


class MatchTest(unittest.TestCase):
    def test_geometry(self):
        self.assertEqual(PANEL.offsets(11)[1::3], (15, 25, 34, 39))
        self.assertEqual(HEAD[1]-HEAD[0], CONTACT[1]-CONTACT[0])
        self.assertEqual(CONTACT[0]-HEAD[0], PANEL.P << 10)
        self.assertEqual(CONTACT[0]+2*place(CONTACT[0])-3, 8443155)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for exact runs")
    def test_shared_read(self):
        a, b = [replay(w)[1] for w in ("10", "01")]
        self.assertEqual((a["h3"], b["h3"]), ("0", "1"))
        self.assertEqual((a["pin"], b["pin"]), ("1", "0"))
        self.assertEqual(a["m2"], b["m2"])


if __name__ == "__main__":
    unittest.main()
