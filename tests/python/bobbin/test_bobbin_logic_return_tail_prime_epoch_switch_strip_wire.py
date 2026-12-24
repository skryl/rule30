"""A migrating source, a computing destination and an unbounded approach."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_wire as wire
from research.general.rule30.rule30 import words


class StripWireTest(TestCase):
    def test_spacing_and_three_independent_bits(self):
        for n in (0, 1, 11):
            base = wire.layout(n, 0, 0, 0, "0110")
            self.assertEqual("".join(str(base[j]) for j in range(-12, 0)), train.UNIT)
            for s, e, d, site in ((1, 0, 0, 9), (0, 1, 0, 12*(4+n)),
                                  (0, 0, 1, 12*(4+n)+7)):
                alt = wire.layout(n, s, e, d, "0110")
                self.assertEqual([i for i in range(len(base.data)) if base[i] != alt[i]], [site])

    def test_packet(self):
        for suffix in words(6):
            for e in range(2):
                for d in range(2):
                    word = train.send(train.register(e, d) + suffix)
                    self.assertEqual(word[:13], train.register(e, d ^ e) + wire.ports(e, d))

    def test_native_both_parities(self):
        for n in (0, 1, 14, 25):
            for j in range(8):
                s, e, d = map(int, f"{j:03b}")
                _, tick, answer, result, last = wire.replay(n, s, e, d, "01011", 5)
                self.assertEqual(tick, 8*n + 33)
                self.assertEqual(result, d ^ (e & n))
                self.assertEqual(answer, s ^ (e & (d if n % 2 else 1-d)))
                self.assertEqual(last, tick + 39)

    def test_repeated_output(self):
        _, _, _, _, last = wire.replay(0, 0, 1, 1, "", 120)
        self.assertEqual(last, 992)
