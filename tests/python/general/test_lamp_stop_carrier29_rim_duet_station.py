from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_station as station
from research.general.orbits.orbits import EXE


class DuetStation(TestCase):
    def test_phases(self):
        ref = station.board("", ("00",))
        row = station.board("1", ("01", "11"))
        self.assertEqual((ref.left, ref.right), (row.left, row.right))
        self.assertEqual((row.start-ref.start) % 180380, 0)
        self.assertEqual((row.start+len(row.data)-ref.start-len(ref.data)) % 35, 0)
        with self.assertRaises(ValueError):
            station.board("1", ("01",))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_operands(self):
        for a, b in product((0, 1), repeat=2):
            r = station.observe("", (f"{a}{b}",))
            self.assertEqual(r[1:], (1470, 0, a, 1-(a & b), 56070))

    @skipUnless(EXE.is_file() and environ.get("RULE30_STATION_WIDE") == "1",
                "set RULE30_STATION_WIDE=1 for the 4.56-million-tick run")
    def test_second_record(self):
        r = station.observe("1", ("01", "11"))
        self.assertEqual(r[1:], (4510970, 1, 1, 0, 4565570))


if __name__ == "__main__":
    main()
