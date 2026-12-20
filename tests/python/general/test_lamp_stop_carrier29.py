from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29 as lib
from research.general.orbits.orbits import EXE


class Carrier29(TestCase):
    def test_idle(self):
        for d in range(2):
            for p, row in enumerate(lib.plates(d)):
                trit = "2" if row[0] == "1" else row[1]
                self.assertEqual(trit, lib.CLOCK[(p+1-d) % 29])
        self.assertEqual(len(lib.CLOCK), 29)

    def test_slot(self):
        # These are candidate active delays. Balancing the five clocks
        # is exact arithmetic even though physical closure is open.
        table = (("12340", (45, 45, 38, 44, 55)),
                 ("12043", (1073, 1073, 1080, 1101, 1069)))
        for i, word in enumerate(lib.BLOCKS):
            self.assertEqual(len(lib.segment(i, 26)), lib.WIDTH)
            self.assertEqual(word.count("0")+word.count("1")*lib.B.count("0"),
                             lib.SHIFT)
            for start in range(5):
                s = start
                t = 0
                for c in word:
                    mapping, costs = table[int(c)]
                    t += costs[s] + int(c)*4*227
                    s = int(mapping[s])
                self.assertEqual(s, int(lib.MAPS[i][start]))
                self.assertEqual(t, lib.TICKS+lib.PHASES[s]-lib.PHASES[start])
        orbit = ["01234"]
        for x in orbit:
            for y in lib.MAPS:
                z = "".join(y[int(i)] for i in x)
                if z not in orbit:
                    orbit.append(z)
        self.assertEqual(len(orbit), 60)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_replay(self):
        for script in ["".join(s) for s in product("01234", repeat=2)] + [
                "0123401234", "211344410321", "303403214132"]:
            with self.subTest(script=script):
                _, raw = lib.observe(script)
                self.assertEqual([int(c) for c in raw], [s == 2 for s in lib.predict(script)])


if __name__ == "__main__":
    main()
