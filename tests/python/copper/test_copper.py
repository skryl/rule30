from unittest import TestCase, skipUnless

from research.compass.siren.compass_siren import FLAG, body, encode, launch
from research.copper.overview.copper import compact, edge, standby
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class TestCopper(TestCase):
    def test_address(self):
        for w in words(5):
            h = edge(w)
            diff = body(FLAG) ^ body(encode(w))
            self.assertEqual(diff & -diff, 1 << h)
        for j in (0, 3, 12, 257):
            for u in words(2):
                for m in (0, 7, 160):
                    delay = standby(j, u, m)
                    self.assertGreater(delay, 0)
                    k = j+3*len(u)
                    self.assertEqual(launch(j, u+FLAG)+delay, 1 << (k+12+m))
                    for w in words(2):
                        age = launch(j, u+encode(w))+delay
                        self.assertEqual(age & -age, 1 << (k+edge(w)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            standby(-1, "")
        with self.assertRaises(ValueError):
            standby(0, "", -1)

    @skipUnless(EXE.is_file(), "the physical replay needs the native runner")
    def test_flight(self):
        _, rows, changed = compact()
        self.assertEqual([(x.word, x.tick, x.ray, x.pair) for x in rows],
                         [("", 51585, -16, "10"), (FLAG, 131073, -16, "01"),
                          ("0000", 126465, -25, "11"), (FLAG, 131073, -25, "01"),
                          ("1000", 126529, -15, "11"), (FLAG, 131073, -15, "01")])
        for quiet, marked in zip(rows[::2], rows[1::2], strict=True):
            self.assertEqual(quiet.column[:-1], marked.column[:-1])
            self.assertEqual((quiet.column[-1], marked.column[-1]), ("0", "1"))
            self.assertEqual(quiet.bit+marked.bit, "10")
            self.assertEqual(set(marked.west), {"0"})
        self.assertEqual(changed, "1"*13)
