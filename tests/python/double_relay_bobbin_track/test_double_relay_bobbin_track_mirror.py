import unittest

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, chunks
from research.double_relay_bobbin_track.mirror import double_relay_bobbin_track_mirror as mirror
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.two_ray.overview.two_ray import State


class MirrorTests(unittest.TestCase):

    def test_same_program(self):
        for a in range(6):
            for b in range(6):
                c = State(0, a, b)
                for _ in range(2*min(a, b)+2):
                    c = c.step(mirror.PROGRAM)
                self.assertEqual(c.pc, 2 if a <= b else 3)
                later = c.step(mirror.PROGRAM)
                self.assertEqual(later.y-c.y, int(a > b))

    def test_against_literal_queue_body(self):
        # Independent exact expansion, including repeated and shared leaves.
        for bank in ("0", "1", "010", "01101"):
            buf = Builder(len(bank))
            pair = buf.join((buf.run(2), buf.run(-3), buf.run(1)))
            word = buf.join((buf.run(-2), pair, pair, buf.run(3)))
            direct = body(encode("".join(chunks(word, bank))))
            offset = body(encode(bank)) - body(encode("0"*len(bank)))
            for m in (1, 6, 7, 35, 97, 256, 99991):
                static = mirror.ZERO * sum(mirror.BASE**i for i in range(word.bits))
                total = static + mirror.coefficient(word, m)*offset
                self.assertEqual(total % m, direct % m)

    def test_fixed_latch(self):
        self.assertEqual(mirror.witness(4, 35),
                         mirror.Witness(4, 16, 13521072647634944, 1649300996096, 24))
        for k, m in ((0, 1), (4, 2), (19, 77), (7, 997), (1024, 7)):
            r = mirror.witness(k, m)
            self.assertTrue(k <= r.a < r.b <= k+m)
            self.assertTrue(k <= r.common < r.bits)

    def test_invalid(self):
        for k, m in ((-1, 1), (0, 0), (3, -1)):
            with self.assertRaises(ValueError):
                mirror.witness(k, m)


if __name__ == "__main__":
    unittest.main()
