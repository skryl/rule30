from itertools import product
from random import Random
from unittest import TestCase

from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import TABLE
from research.watch_head_canal.overview.watch_head_canal import WALL
from research.watch_head_canal.gap.watch_head_canal_gap import SHUT, install, replay, verify, west


class Gap(TestCase):
    def test_lock(self):
        self.assertEqual(verify(), {220, 476, 732, 1244, 1500, 1756, 2012})

    def test_column_preparation(self):
        for n in (0, 13, 127):
            width = 41*(n+37)
            buf = bytearray(int((WALL*20)[:width][::-1], 2).to_bytes((width+7)//8, "little"))
            for c in reversed("0"*n+SHUT):
                state = int(c)
                for i, block in enumerate(buf):
                    state, buf[i] = TABLE[state][block]
            raw = "".join(f"{x:08b}"[::-1] for x in buf)[:width][::-1]
            self.assertEqual(west(n), raw)
            self.assertEqual(install(n, "111").start, 1-width)

    def test_window(self):
        for n, bits in product(range(8), ("", "0", "11", "0101", "0001", "00001100")):
            t = bits[:n].find("1")
            self.assertEqual(replay(n, bits).first, None if t < 0 else t)
        rng = Random(30)
        for n in (0, 1, 12, 41, 155, 997):
            bits = "0"*n+"1"+"".join(rng.choice("01") for _ in range(169))
            self.assertIsNone(replay(n, bits).first)
            self.assertEqual(replay(n+1, bits).first, n)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(-1, "1")
        with self.assertRaises(ValueError):
            install(1, "20")
