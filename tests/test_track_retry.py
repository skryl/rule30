"""Compare two distinct encodings. The dates below use different clocks."""
import unittest

from research.compass_queue.overview.compass_queue import header
from research.forward_loom.retry.forward_loom_retry import P, W, X, reference
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, Program, words
from research.track.signal.track_signal import table


def experiment(tail):
    bits = P*8+tail
    result = [bits]
    rules = table("1011")
    for k in range(520):
        w = result[-1]
        if not w:
            break
        result.append(w[1:]+(rules[k % 8] if w[0] == "1" else ""))
    return result


class Transfer(unittest.TestCase):
    def test_unchanged_sender(self):
        # The original circuit keeps its own five-rule cursor. Force
        # every gate open so reception cannot account for a miss.
        x = reference(0, "x", 106, "1")
        w = reference(0, "w", 106, "1")
        self.assertFalse(x.sent)
        self.assertEqual(w.sent, tuple(range(46, 106)))
        self.assertEqual(w.sent[0]*5, 230)
        self.assertEqual(w.alarms[0], 86009*46+952)
        for tail, done in ((X, 517), (W, 409)):
            states = experiment(tail)
            self.assertEqual(states[-2:], ["0", ""])
            self.assertEqual(len(states), done+1)
        self.assertEqual(len(experiment(W)[230]), 67)
        self.assertEqual(len(experiment(X)[230]), 79)


    def test_continuous_reading(self):
        # Every installed row agrees at sites 2..9 with one right-moving
        # tick of the static header. Check that whole light cone.
        for p in words(4):
            if not p:
                continue
            data = header(Program(table(p)))
            seed = Row("1"+data+"1")
            windows = [(1+t, 5, 4) for t in range(3)]
            for mode in ("python", "auto"):
                _, samples = sample(seed, windows, mode)
                self.assertEqual(list(samples), ["1010", "0010", "0110"])
