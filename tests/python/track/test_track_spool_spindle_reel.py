"""Generated one-cell Z causality and the next literal write epoch."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle as s
from research.track.spool import spindle_reel as r
from tests.python.track.test_track_spool_spindle_burst import source


def successor(phase, tape):
    """Another full write pass by independent individual pops."""
    assert phase == 0
    table = ["001000000000", "000100000000"]
    for _ in range(len(tape)):
        head, tape = tape[0], tape[1:]
        if head == "1":
            tape += table[phase]
        phase = (phase+1) % 8
    return phase, tape


class Reel(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_next_write(self):
        words = ["".join(x) for n in (1, 2, 4, 5) for x in itertools.product("01", repeat=n)]
        words.extend(["100101110", "0100100001", "1101"*5, "01100111"*4])
        for word in words:
            n = s.depth(len(word))
            for payload in ("", "00", "1", "1010"):
                _, rows = r.replay(word, payload, mask=lambda i, j: (i+j) % 3 == 0)
                expected = list(source(word, payload))
                expected.append(successor(*expected[-1]))
                self.assertEqual(list(r.epochs(payload, n, rows)), expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full replay")
    def test_altered_high(self):
        for word in ("11111", "110101011", "1001011001", "11001"*4):
            payload = "101011"
            n = s.depth(len(word))
            _, normal = r.replay(word, payload)
            for i in range(1 << n, len(word), 2 << n):
                alt = word[:i]+str(int(word[i]) ^ 1)+word[i+1:]
                _, expected = r.replay(alt, payload)
                for j, bit in enumerate(payload):
                    if bit != "1":
                        continue
                    _, actual = r.replay(word, payload, edit=(i, j))
                    changed = 2*n+1+2*(j+2)
                    self.assertEqual(normal[changed-1][i][6], word[i])
                    self.assertEqual(actual, normal[:changed]+expected[changed:])
                    self.assertEqual(list(r.epochs(payload, n, actual))[-1],
                                     successor(*list(source(alt, payload))[-1]))

    def test_input_is_one_byte(self):
        for word in ("10101", "00001100001", "1111000011"):
            y, size = r.layout(word, "01")
            for i in range(len(word)):
                alt = word[:i]+str(int(word[i]) ^ 1)+word[i+1:]
                z, count = r.layout(alt, "01")
                self.assertEqual(size, count)
                changes = [j for j, (a, b) in enumerate(zip(y.data, z.data)) if a != b]
                self.assertEqual(len(changes), 2)
                self.assertEqual(changes[0]+1, changes[1])

    def test_bad_edits(self):
        for bad in ((0, 1), (2, 0), (2, -1), (2, 2), (3, 1), (6, 1)):
            with self.assertRaises(ValueError):
                r.replay("11111", "01", "python", edit=bad)


if __name__ == "__main__":
    unittest.main()
