import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuseline.queue_veto_fuseline import first010
from research.general.rule30.rule30 import Row, words
from research.track.signal.track_signal import encode, trace
from research.track.span.track_span import age


def receive(value, m, tail, *, flip=False):
    """Run from the contact onwards using the inherited eastern phase."""
    left = "".join(bit(123-i) for i in range(143))
    guard = "".join(bit(85+i) for i in range(1, 12))
    site = 6+13*m
    x = Row(str(int(value))+guard+tail, site, left)
    windows = [(t, 0, 1) for t in range(450)]
    _, values = sample(x, windows, "auto", flip=(0, site) if flip else None)
    return first010("".join(values))


class PhaseTests(unittest.TestCase):
    def test_aligned_copy(self):
        for program in ("0", "1", "00100", "001001"):
            stride = 1 << (56+8*len(program))
            for word in words(3):
                origin = age(0, encode(word))
                for j, tape in trace(program, word, 48):
                    n = age(j, tape)-origin
                    copies = [40*stride*(origin+n+((1+4*k) << j)) % 143
                              for k in range(143)]
                    self.assertEqual(set(copies), set(range(143)))
                    self.assertEqual(copies.count(39), 1)

    def test_contact(self):
        for m in (1, 2, 9):
            for tail in words(2):
                self.assertEqual(receive(True, m, tail), 17+26*m)
                self.assertIsNone(receive(False, m, tail))
                self.assertIsNone(receive(True, m, tail, flip=True))
