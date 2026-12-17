import unittest

from research.hidden_tile.relay.hidden_tile_relay import install, read


class RelayTests(unittest.TestCase):
    def test_trigger_and_tails(self):
        word = "00101"
        off, on = install(word, False), install(word, True)
        self.assertEqual(off.start, -78 * len(word))
        self.assertEqual(off.left, on.right[::-1])
        self.assertEqual([off.start + j for j, (a, b) in enumerate(zip(off.data, on.data))
                          if a != b], [89])

    def test_independent_replays(self):
        word = "101001"
        for launch in (True, False):
            _, passages = read(word, launch, diagnostic=True, scalar=True)
            bits = word + "00" if launch else "0" * 8
            self.assertEqual("".join(str(a.second) for a in passages), bits)
            self.assertEqual((passages[-1].tick, passages[-1].site), (568, 4))

    def test_longer_tape(self):
        word = "111100101001" * 3
        _, pulses = read(word, extra=5, backend="python")
        self.assertEqual("".join(str(x.first) for x in pulses), word + 5 * "0")

    def test_padding(self):
        self.assertEqual(len(read("")[1]), 2)
        with self.assertRaises(ValueError):
            install("x")
        with self.assertRaises(ValueError):
            install("1", 2)
        with self.assertRaises(ValueError):
            read("", extra=0)
