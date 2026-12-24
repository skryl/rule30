"""Exhaust inverse wind phases and replay finite west-moving age certificates."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def backward(word, pair):
    b, c = pair
    for out in reversed(word):
        b, c = int(out) ^ (b | c), b
    return b, c


def anchor(source, age):
    """Translate the right-moving frame, keeping the original eastern period."""
    offset = 20*(2*age // 20)
    _, (data,) = sample(source, [(age, -60+age-offset, offset+61)])
    return Row(data, -60, right=switch.WIND)


def templates(source, top):
    # The 20 candidate origins share a single fixed observation window.
    jobs = [(t, -60-t, 61+22*t+19) for t in range(top+1)]
    _, images = sample(source, jobs)
    return [{word[q:q+61+22*t] for q in range(20)} for t, word in enumerate(images)]


class SwitchAnchorTest(TestCase):
    def test_inverse(self):
        source = switch.row(0, 19)
        _, periods = sample(source, [(t, t+1, 20) for t in range(13)])
        self.assertEqual(periods[0], switch.WIND)
        self.assertEqual(periods[-1], periods[0])
        self.assertEqual(len(set(periods)), 12)
        for t, word in enumerate(periods[1:]):
            forced = {backward(word, pair) for pair in product(range(2), repeat=2)}
            self.assertEqual(forced, {tuple(map(int, periods[t][:2]))})

    def test_anchored(self):
        source = switch.row(0, 19)
        top = 96
        choices = templates(source, top)
        self.assertTrue(all(len(words) == 20 for words in choices))
        for age in range(0, top+1, 12):
            row = anchor(source, age)
            # Test every tick, including dates beyond the last certificate.
            jobs = [(t, -60-t, 61+22*top) for t in range(top+17)]
            _, frames = sample(row, jobs)
            for t, word in enumerate(frames):
                detected = [a for a in range(top+1) if word[:61+22*a] in choices[a]]
                self.assertEqual(detected, [age+t] if age+t <= top else [])
