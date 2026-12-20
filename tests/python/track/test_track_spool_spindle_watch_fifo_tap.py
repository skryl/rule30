"""A physical high-phase generated letter directly starts the delayed queue."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as spindle
from research.track.spool import spindle_watch_fifo_tap as tap
from tests.python.track.test_track_spool_spindle_burst import source
from tests.python.track.test_track_spool_spindle_reel import successor


class Tap(unittest.TestCase):
    def test_adapter(self):
        width, ticks, code = tap.PLATE
        for b, u in itertools.product(range(2), range(256)):
            z = (((256*u)+(64 << b)) << width)+code
            for _ in range(ticks):
                z ^= (z >> 1) | (z >> 2)
            self.assertEqual(z % 32768, 0x6C00 if b else 0x4C00)

    def test_support(self):
        for word in ("00100", "010101010", "0011001100", "00111000111000111"):
            n = spindle.depth(len(word))
            for ordinal, i in enumerate(range(1 << n, len(word), 2 << n)):
                alt = word[:i]+str(1-int(word[i]))+word[i+1:]
                a, _ = tap.layout(word, "10101", 6, 1, ordinal)
                b, _ = tap.layout(alt, "10101", 6, 1, ordinal)
                self.assertEqual(a.start, b.start)
                self.assertEqual([j+a.start for j, (u, v) in enumerate(zip(a.data, b.data))
                                  if u != v], [-2, -1])

    def test_scalar(self):
        _, trace = tap.replay("00100", "101", backend="python")
        self.assertEqual(trace.mark, (55, -37))
        self.assertEqual([r.tape for r in trace.queue], ["01", "1"]*3+["01"])
        _, changed = tap.replay("00100", "101", backend="python", edit=True)
        self.assertEqual(changed.before, "1")
        self.assertEqual([r.tape for r in changed.queue], ["00", "0"]+[""]*5)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the extended replay")
    def test_full_command(self):
        words = ["".join(w) for w in itertools.product("01", repeat=5)]
        words.extend(("011001001", "1000111001", "11100"*4, "01011"*8))
        payload = "1011"
        for word in words:
            n = spindle.depth(len(word))
            expected = list(source(word, payload))
            expected.append(successor(*expected[-1]))
            for ordinal, i in enumerate(range(1 << n, len(word), 2 << n)):
                _, trace = tap.replay(word, payload, delay=2, ordinal=ordinal,
                                      mask=lambda a, z: (a+z) % 2 == 0)
                self.assertEqual(trace.epochs, expected)
                self.assertEqual(trace.before, word[i])
                self.assertEqual(trace.lane, i)
                alt = word[:i]+str(1-int(word[i]))+word[i+1:]
                reference = list(source(alt, payload))
                _, other = tap.replay(alt, payload, delay=2, ordinal=ordinal)
                for pos in (0, 2, 3):
                    _, changed = tap.replay(word, payload, delay=2, ordinal=ordinal,
                                            pos=pos, edit=True)
                    self.assertEqual(changed.before, word[i])
                    self.assertEqual(changed.queue, other.queue)
                    self.assertEqual(changed.epochs[-1], successor(*reference[-1]))
                    self.assertEqual(trace.queue[-1].empty, word[i] == "0")
                    self.assertNotEqual(trace.queue[-1].empty, changed.queue[-1].empty)

    def test_errors(self):
        for kwargs in ({"steps": -1}, {"delay": -1}, {"pos": 1}, {"ordinal": 1}):
            with self.assertRaises(ValueError):
                tap.replay("11111", "10", **kwargs)
        with self.assertRaises(ValueError):
            tap.layout("10r", "1", 2)


if __name__ == "__main__":
    unittest.main()
