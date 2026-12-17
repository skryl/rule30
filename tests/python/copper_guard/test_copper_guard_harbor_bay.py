import unittest

from research.copper_guard.harbor_bay.copper_guard_harbor_bay import LEFT, MENU, STREAM, command, initial, observe, register, sealed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class HarborBayTests(unittest.TestCase):
    def test_table(self):
        self.assertEqual({command(q) for q in range(512)}, set(MENU))
        for q in range(512):
            for b in (0, 1):
                z = register(b) + (q << 10)
                x = Row(f"{z:019b}"[::-1], 1, LEFT, "10")
                _, values = sample(x, [(10, 1, 10)], "python")
                v = command(q)[b]
                self.assertEqual(int(values[0][::-1], 2),
                                 0x273 if v == "H" else register(int(v)))

    def test_menu(self):
        for op, raw in MENU.items():
            for high in range(4):
                self.assertEqual(command(raw + 32 + 128*high), op)
        self.assertEqual((command(6), command(262)), ("H1", "11"))

    def test_return(self):
        for d in (1, 2, 3, 5, 6, 7):
            for tail in ("0", "1", "110001"):
                _, hit, log = observe(sealed(1, d, tail), 96, backend="python")
                self.assertEqual(hit, 86)
                self.assertEqual(tuple(q for _, q, _ in log), STREAM)
                self.assertEqual([b for b, _, _ in log], [1] + [0]*6)
                _, hit, log = observe(sealed(0, d, tail), 96, backend="python")
                self.assertIsNone(hit)
                self.assertEqual(set(log), {(0, 492, "00")})

    def test_moving(self):
        _, hit, log = observe(initial(1), 17000)
        self.assertEqual(hit, 16566)
        self.assertEqual(log[:1650], [(0, 492, "00")]*1650)
        self.assertEqual(log[1650:], [(0, 460, "10"), (1, 169, "00"),
                                     (0, 278, "1H"), (1, 41, "00"), (0, 486, "H1")])
        _, hit, log = observe(initial(0), 20000)
        self.assertIsNone(hit)
        self.assertEqual(set(log), {(0, 492, "00")})

    def test_late(self):
        for t in (16560, 16570, 20200):
            _, hit, log = observe(initial(0), t + 100, pulse=t)
            self.assertEqual(hit, t + 86)
            self.assertEqual(tuple(q for _, q, _ in log[-7:]), STREAM)
