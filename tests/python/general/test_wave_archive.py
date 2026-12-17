from itertools import product
import unittest

from research.general.packets.relay import evolve, packed
from research.general.wave_archive.wave_archive import DOCK, PERIOD, background, padded, prefix, records, replay, seed, window
from research.general.wave_tape.wave_tape import replay as wave

PAIRS = tuple(product((0, 1), repeat=2))


class WaveArchiveTest(unittest.TestCase):
    def test_all_early_results(self):
        for data in product(PAIRS, repeat=2):
            for s in PAIRS[1:]:
                events, outputs = replay(s, data, 11)
                answer = list(wave(s, data))[-1].output
                self.assertEqual(events[-1].output, answer)
                self.assertEqual(len(events) % 3, 0)
                self.assertEqual(outputs, [((1, 1), answer)]*11)

    def test_flipped_result(self):
        data = records(((1, 0), (0, 1), (0, 0)))
        normal, output = replay((1, 0), data, 15)
        changed, other = replay((1, 0), data, 15, True)
        self.assertEqual([e.preload for e in normal], [e.preload for e in changed])
        self.assertEqual(output, [((1, 1), (1, 1))]*15)
        self.assertEqual(other, [((1, 1), (1, 0))]*15)

    def test_terminal_field(self):
        head, ring = background()
        self.assertEqual((len(head), len(ring)), (DOCK, PERIOD))
        for n in range(4):
            data = PAIRS[:n]
            x = seed((0, 1), data)
            self.assertEqual(x.left, ring[64:]+ring[:64])
            self.assertEqual(x.right, "0")
            self.assertTrue(x.data.endswith(window((0, 1), data, 4).data))
            commands = padded(data)
            self.assertEqual(-x.start, DOCK+64+PERIOD*(len(commands)//3))
            word = evolve(packed(x.data), 50*len(commands))
            size = -x.start-80*len(commands)
            for _ in range(12):
                self.assertEqual(word & ((1 << size)-1), packed(prefix((), size)))
                word = evolve(word, 15)
                size -= 24

    def test_scalar_positions(self):
        data = ((1, 1), (0, 1), (1, 0))
        events, outputs = replay((1, 0), data, 6)
        rows = list(window((1, 0), data, 6).cone(-180, 5, 240))
        for j, (_, p) in enumerate(outputs, 1):
            tick = 50*len(events)+15*j
            pos = 180-30*len(events)-9*j
            self.assertEqual((rows[tick][pos], rows[tick][pos+4]), p)
            self.assertEqual((rows[tick-13][pos-13], rows[tick-13][pos-9]), (1, 1))


if __name__ == "__main__":
    unittest.main()
