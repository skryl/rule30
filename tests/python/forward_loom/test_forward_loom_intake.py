import unittest
from random import Random

from research.forward_loom.intake.forward_loom_intake import install, replay, RECEIVERS, PACKETS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class IntakeTests(unittest.TestCase):
    def test_through_first_map(self):
        rng = Random(30)
        for n, width in ((0, 0), (2, 83), (15, 219)):
            tail = "".join(rng.choice("01") for _ in range(width))
            for old in (0, 1):
                for switch in (0, 1):
                    a = replay(n, old, switch, tail=tail, controls=True)
                    self.assertEqual(a.start, 68*(n+2)+36)
                    self.assertEqual((a.packet[4], a.packet[7]), (str(old), str(switch)))
                    self.assertEqual([z[2] for z in a.controls],
                                     [f"{old}{1-switch}"]*3+[f"{1-old}{switch}"])
                    if n == 0:
                        b = replay(n, old, switch, "python", tail=tail, controls=True)
                        self.assertEqual((a.packet, a.routed, a.controls),
                                         (b.packet, b.routed, b.controls))

    def test_one_switch(self):
        for old in (0, 1):
            for n in (0, 4, 16):
                x, y = (install(n, old, b) for b in (0, 1))
                self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                changed = [x.start+i for i, bit in enumerate(x.data) if bit != y.data[i]]
                self.assertEqual(changed, [16876+10*(n+2)+2])

    def test_eastern_extensions(self):
        self.assertEqual(RECEIVERS[0] ^ RECEIVERS[1], 1 << 18)
        for old, receiver in enumerate(RECEIVERS):
            for extension in range(128):
                bits = f"{(receiver | extension << 23):030b}"[::-1]
                _, (packet,) = sample(Row(bits), [(11, 11, 8)], "python")
                self.assertEqual(int(packet[::-1], 2), PACKETS[2*old + (extension & 1)])

    def test_invalid(self):
        for args in ((-1, 1, 1), (0, 2, 1), (0, 1, 3), (0, 0, 0, "bad")):
            with self.assertRaises(ValueError):
                install(*args)
