"""Moving register, exact count release and later decision."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_head as head
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.rule30.rule30 import words


class StripTrainTest(TestCase):
    def test_conditional_flip_and_free_suffix(self):
        for v in words(4):
            for e in range(2):
                for d in range(2):
                    code = train.register(e, d)
                    word = train.pins(e, d) + v
                    for _ in range(3):
                        word = train.send(word)
                    self.assertEqual(word[:11], code)
                    self.assertEqual(train.send(code + v)[:11], train.register(e, d ^ e))
                    self.assertEqual(code[:9] + code[10:], train.register(e, d ^ e)[:9] + "1")
                    self.assertEqual(code[9], str(d))

    def test_carrier(self):
        for v in words(6):
            self.assertEqual(train.send("0001" + v), "0001" + train.send(v))
            x = train.UNIT + v
            for cmd in ((4, 4), (2, 0), (2, 0)):
                self.assertEqual(head.instruction(x), cmd)
                x = head.rewrite(x)
            self.assertEqual(x, train.send(v))

    def test_independent_pins(self):
        for count in (0, 1, 17):
            x = train.launch(count, 0, 0, "10110100")
            for e, d, i in ((1, 0, 0), (0, 1, 7)):
                y = train.launch(count, e, d, "10110100")
                self.assertEqual([k for k, (a, b) in enumerate(zip(x, y)) if a != b],
                                 [12 * (3 + count) + i])

    def test_actual_rows_and_branch(self):
        for n in (0, 1, 8, 33):
            for e in range(2):
                for d in range(2):
                    _, x, r, t, p, width = train.replay(n, e, d, "011001")
                    self.assertEqual(x, d ^ (e & n))
                    self.assertEqual(r, 8*n + 33)
                    self.assertEqual(t, r + 2 + x)
                    self.assertEqual(p, 4*(3+n) + 2 + e)
                    self.assertEqual(width + 2*p, len(train.launch(n, e, d, "011001")) + t)
