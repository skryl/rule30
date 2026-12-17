from itertools import product
from unittest import TestCase, skipUnless

from research.copper_guard.carrier.copper_guard_carrier import install, listen, load
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class TestGuardCarrier(TestCase):
    def test_legal(self):
        for flags, data in product(("00", "01", "10", "11"), repeat=2):
            x = install(flags, data)
            mode, bits, hits = listen(x, 150)
            self.assertEqual(hits, [48*i+9 for i, a in enumerate(flags) if a == "1"])
            self.assertEqual(bits[24::48], data+"0")
            if mode != "python":
                self.assertEqual(bits, listen(x, 150, backend="python")[1])
        self.assertFalse(listen(install("", ""), 150)[2])

    def test_append(self):
        for tape in ([], [False], [True, False], [True, False, False]):
            x, y = load(tape), load(tape+[None])
            i = len(tape)*96
            self.assertEqual([k for k in range(-i-96, 48) if x[k] != y[k]], [-i])
            self.assertFalse(listen(x, i+72)[2])
            _, bits, hits = listen(y, i+72)
            self.assertEqual(hits, [i+9])
            self.assertEqual(bits[24::96], "1"*len(tape)+"0")
            self.assertEqual(bits[72::96], "".join(str(int(b)) for b in tape)+"0")

    def test_port(self):
        for bit in range(2):
            for east in range(256):
                cone = (east << 19) | (0x49652+(bit << 13))
                x = Row(f"{cone:027b}"[::-1], -13)
                seen = "".join(str(b) for b, in x.cone(0, 0, 13))
                self.assertEqual(seen, ("01011000101111", "10100001000111")[bit])

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_distant_read_and_veto(self):
        n = 17
        x = install("0"*n+"1", "01"*9)
        y = install("0"*(n+1), "01"*9)
        self.assertEqual([i for i in range(x.start, 1) if x[i] != y[i]], [-48*n])
        for j in (0, 1, 12):
            arrival = 48*(n+j)
            self.assertEqual(listen(x, arrival+100, station=48*j)[2], [arrival+9])
        for t in (0, 12, 300, 48*n-12, 48*n):
            self.assertFalse(listen(x, 48*n+96, flip=(t, t-48*n))[2])
