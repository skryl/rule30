from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_pair_hybrid as hy
from research.general.orbits.orbits import EXE


class PairHybrid(TestCase):
    def test_generators(self):
        self.assertEqual(hy.PHASE[:2], hy.meter.FIELDS)
        labels = ("20020201222", "200212200020", "202121212", "12202122")
        for gate, (trim, _) in hy.PATHS.items():
            self.assertEqual(len(hy.panel(gate)), 10734)
            spin = "1302" if trim[0] == "R" else "2031"
            for p, destination in enumerate(hy.pair.GATES[gate][0]):
                with self.subTest(gate=gate, state=p):
                    marker = labels[int(spin[p])]
                    delay = 100+int(trim[1+p])
                    for tile in hy.tiles(gate):
                        gain, marker = hy.prime.advance(int(tile), marker)
                        delay += gain
                    self.assertEqual(delay, 626)
                    self.assertTrue(marker.startswith(labels[int(destination)]))

    def test_wiring(self):
        alpha, beta, gamma = hy.DEMO
        a = hy.install((alpha, beta), "00")
        b = hy.install((alpha, beta), "11")
        self.assertEqual(len(a.data), 108+2*hy.WIDTH)
        self.assertEqual([j for j in range(len(a.data)) if a[-j] != b[-j]], [9, 18])
        c = hy.install((gamma, beta), "00")
        self.assertNotEqual(a.data, c.data)
        self.assertEqual(a.data[:hy.WIDTH], c.data[:hy.WIDTH])
        self.assertEqual(a.data[:hy.WIDTH][::-1], hy.record(beta))

    def test_invalid(self):
        for word in ("1113/0123", "1111=0123", "1111/0143", "X"):
            with self.assertRaises(ValueError):
                hy.record(word)

    @skipUnless(EXE.is_file(), "compile orbit_fast to replay full instructions")
    def test_live_strobe(self):
        row = hy.install(hy.DEMO)
        self.assertEqual(hy.read(row, 3)[1],
                         (("00", 0), ("11", 1), ("11", 0), ("00", 0)))
        self.assertEqual(hy.strobes(row, 3)[1], "1011")

    @skipUnless(EXE.is_file(), "compile orbit_fast to replay full instructions")
    def test_signed_and_periodic(self):
        for start in ("00", "01", "10", "11"):
            row = hy.install(("0000/1111",), start, repeat=("2222/2301",))
            self.assertEqual(hy.read(row, 3)[1],
                             ((start, 0), ("01", -1), ("11", 0), ("01", 1)))
