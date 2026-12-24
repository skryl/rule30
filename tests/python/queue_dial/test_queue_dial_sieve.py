import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.sieve.queue_dial_sieve import (
    Cell, Chain, Controller, Relay, Scout, Visit, replay,
)


def bit(n):
    q = (n & -n).bit_length()-1
    return int(q % 3 == 0)


class Sieve(unittest.TestCase):
    def test_single_lane_and_marker(self):
        for pole in (0, -4, -6, -52):
            scout, relay = Scout(pole), Relay()
            bits = 1
            for tick in range(1300):
                relay.advance(bits)
                raw = tick+pole >= 0 and bits >> (tick+pole) & 1
                c, marker = scout.advance(tick, raw, relay)
                a, rem = divmod(tick+pole, 6)
                self.assertEqual(marker, tick == -7*pole)
                self.assertEqual(c, bit(a) if a > 0 and not rem else None)
                bits ^= (bits << 1) | (bits << 2)

    def test_every_phase_and_folds(self):
        for phase in range(3):
            cell = Cell(phase)
            for n in range(1, 4097):
                self.assertEqual(cell.flags(), (n == 1, n % 2 == 0, n <= 2))
                decision = cell.observe(bit(n << phase))
                self.assertEqual(decision, (n % 2 == 0, n % 4 == 2))
                self.assertEqual(len(cell.previous), 12)

    def test_same_feed_different_activation(self):
        # No field, original word or queue length reaches these controllers.
        p = Program(("",))
        for d, expected in [(0, ["halt"]), (4, ["0", "halt"]),
                            (6, ["1", "halt"]), (52, ["0", "1", "halt"])]:
            ctl, chain, answers = Controller(p), Chain(), []
            for t in range(900):
                a, rem = divmod(t, 6)
                chain.advance(bit(a) if a and not rem else None)
                answer = ctl.advance(chain, t == 6*d)
                if answer is not None:
                    answers.append(answer)
                    if answer == "halt":
                        break
            self.assertEqual(answers, expected)

    def test_short_words(self):
        for w in words(2):
            _, visits, _, _ = replay(Program(("",)), w, 900, stride=31)
            self.assertEqual([v.answer for v in visits], [*w, "halt"])
            self.assertEqual(visits[-1].tick, sum((4+2*int(b))*8**i for i, b in enumerate(w))
                             +12*8**len(w)+6*len(w))

    def test_alert_in_flight(self):
        _, visits, _, _ = replay(Program(("0",)), "1", 785, stride=19)
        self.assertEqual(visits, [Visit(102, "1"), Visit(774, "0")])

    def test_generated_low_full_history(self):
        _, visits, total, used = replay(Program(("0",)), "1", 800)
        self.assertEqual(visits, [Visit(102, "1"), Visit(774, "0"), Visit(786, "halt")])
        self.assertEqual((total, used), (787, 8))

    def test_both_orders(self):
        for rule, middle in (("01", 3078), ("10", 2310)):
            _, visits, total, used = replay(Program((rule, "", "")), "1", 6200, stride=61)
            self.assertEqual(visits, [Visit(102, "1"), Visit(middle, rule[0]),
                                      Visit(6150, rule[1]), Visit(6168, "halt")])
            self.assertEqual((total, used), (103, 11))
