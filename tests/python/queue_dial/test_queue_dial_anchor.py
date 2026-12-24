import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.queue_dial.anchor.queue_dial_anchor import (
    Network, Relay, Visit, locate, replay, seed,
)


class Anchor(unittest.TestCase):
    def test_localization(self):
        for w in words(3):
            for j in (-303, -1, 0, 27):
                row = seed(w, j)
                self.assertEqual(locate(row), (j, j+body(w)+2))
                self.assertEqual(row.data.count("1"), 3)

    def test_raw_comparisons(self):
        # Run each comparison from its own launch and use a table of
        # literal field values for the reference on every moving ray.
        steps = 48
        for w in ("", "1", "10"):
            row = seed(w, -20)
            _, r = locate(row)
            lo = r-steps-1
            field = list(row.cone(lo, r+steps, steps))
            relay = Relay()
            bits = int(row.data, 2)
            stored = set()
            count, result = {}, {}
            for t in range(steps+1):
                relay.advance(bits, t)
                writes = set()
                for a in range(t+1):
                    for side in (0, 1):
                        ray = 2*(t-a)+side
                        c = count.get(a, 0)
                        value = field[t][r+t-ray-lo]
                        ref = field[t-a][r-(t-a)-side-lo]
                        if a not in result and value != ref:
                            result[a] = int(c == 0)
                            writes.add(ray)
                        count[a] = (c+(ray in stored)) % 3
                    self.assertEqual(relay.packet(2*(t-a)), result.get(a))
                stored |= writes
                bits ^= (bits << 1) | (bits << 2)

    def test_every_bit_and_physical_opening(self):
        for w in words(2):
            row = seed(w, 13)
            net = Network(row)
            bits = int(row.data, 2)
            m = body(w)+2
            for tick in range(750):
                color, marker = net.advance(bits, tick)
                a, rem = divmod(tick-3*m, 6)
                wanted = int(((a & -a).bit_length()-1) % 3 == 0) if a > 0 and not rem else None
                self.assertEqual((color, marker), (wanted, tick == 3*m+6*body(w)))
                bits ^= (bits << 1) | (bits << 2)
            self.assertEqual(net.marker.crossing, (body(w)//2, 13+body(w)//2))

    def test_translations(self):
        for w in words(2):
            for offset in (-11, 8):
                _, home, _, visits, _ = replay(Program(("",)), w, 1050, offset, stride=83)
                self.assertEqual(home, offset)
                self.assertEqual([v.answer for v in visits], [*w, "halt"])

    def test_before_input(self):
        _, _, crossing, visits, _ = replay(Program(("1",)), "11", 25, 51)
        self.assertIsNone(crossing)
        self.assertEqual(visits, [])

    def test_full_history(self):
        _, home, trigger, visits, total = replay(Program(("0",)), "1", 830, -37)
        self.assertEqual((home, trigger), (-37, (3, -34)))
        self.assertEqual(visits, [Visit(120, "1"), Visit(792, "0"), Visit(804, "halt")])
        self.assertEqual(total, 805)

    def test_both_orders(self):
        for rule, middle in (("01", 3096), ("10", 2328)):
            _, _, _, visits, total = replay(Program((rule, "", "")), "1", 6200, 49, stride=61)
            self.assertEqual(visits, [Visit(120, "1"), Visit(middle, rule[0]),
                                      Visit(6168, rule[1]), Visit(6186, "halt")])
            self.assertEqual(total, 103)
