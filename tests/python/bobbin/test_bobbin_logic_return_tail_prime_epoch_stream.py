import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_stream as stream


class StreamTest(unittest.TestCase):
    def test_coverage(self):
        self.assertEqual(len(stream.representatives()), 4116)
        self.assertEqual(set(stream.table()), set(range(65536)))

    def test_rotations(self):
        for code in (0, 1, 2, 3, 41970, 58293, 21845, 65535):
            for _ in range(16):
                self.assertEqual(stream._script(stream.compile_word(code)), code)
                code = stream.rotate(code)

    def test_strobe(self):
        for code in (0, 1, 39173, 10312, 65535):
            for seed in (0, 13):
                _, events = stream.replay(code, seed, 40, 48)
                self.assertEqual(events[0].register, seed)
                self.assertEqual(events[0].controller, events[-1].controller)
                for a, b in zip(events, events[1:]):
                    bit = (code >> (a.index % 16)) & 1
                    self.assertEqual((a.register ^ b.register) & 1, bit)

    def test_layout(self):
        row = stream.board(1312, 123, 37)
        self.assertEqual((row.start, row.left, row.right), (-64, "0", stream.WIND))
        self.assertEqual(int(row.data[:37], 2), 123)

    def test_python(self):
        args = (438, 91, 22, 20)
        self.assertEqual(stream.replay(*args)[1], stream.replay(*args, backend="python")[1])

    def test_bounds(self):
        for v in (-1, 65536):
            with self.assertRaises(ValueError):
                stream.compile_word(v)
        with self.assertRaises(ValueError):
            stream.board(0, 4, 2)
        with self.assertRaises(ValueError):
            stream.replay(0, beats=0)
