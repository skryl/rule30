from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, cone, sample
from research.watch_head.sieve_blocks.watch_head_sieve_blocks import (
    HEAD, PROGRAM, Record, address, decode, destination, encode, layout, replay, tape,
)
from research.watch_head.siren.watch_head_siren import LEFT


class Blocks(TestCase):
    def test_generation(self):
        self.assertEqual(HEAD, 215)
        for b in "01":
            for n in range(20):
                data = tape(n, b)
                self.assertEqual(len(data), 2*n+1)
                self.assertEqual(data[address(n)], b)
                self.assertEqual(tape(3*n+1, b),
                                 "".join("100" if s == "1" else "001" for s in data))
                states = list(PROGRAM.states(data, 3*n+1))
                self.assertEqual(sum(w.startswith("1") for _, w in states[:3*n]), n)
                self.assertEqual(states[3*n], (0, b))
                for j in range(3*n+1):
                    self.assertEqual(decode(63-16*(3*n-j), b), states[j])

    def test_whole_row_return(self):
        for n in (0, 1, 2):
            for b in "01":
                board = encode(tape(3*n+1, b))
                after = encode(tape(n, b))
                full = cone(after, after.start-155, 100)
                query = [(48*(2*n+1), after.start-155, len(full))]
                self.assertEqual(sample(board, query, "python")[1], [full])

    def test_scope(self):
        for other in ("", "11", "000", "10010", "011x"):
            with self.assertRaises(ValueError):
                encode(other)
        with self.assertRaises(ValueError):
            replay("001", True)
        self.assertEqual(layout(1, "010"[address(1)]), encode("001"))
        self.assertEqual(list(PROGRAM.states("010", 1))[-1], (1, "10"))
        with self.assertRaises(ValueError):
            encode("010")

    def test_exteriors(self):
        for n in (0, 1, 3):
            for b in "01":
                x = encode(tape(n, b))
                self.assertEqual((x.start, len(x.data)), (1-744*n, 63+696*n))
                self.assertEqual((x.left, x.right), (LEFT, "0"))
                target = LEFT[::-1] + destination(b) + 64*"0"
                windows = [(48*n, -154, len(target))]
                self.assertEqual(sample(x, windows, "python")[1], [target])
                self.assertEqual(cone(x, 53-48*n, 54-48*n), b)

    @skipUnless(EXE.is_file(), "native replay")
    def test_rejected_early(self):
        for n in (1, 4, 13):
            t = 48*n
            self.assertEqual(replay(tape(n, "0"))[1],
                             Record(n, "0", None, t, None, False, (t-2,), None, t+1260))

    @skipUnless(EXE.is_file(), "native replay")
    def test_repeated_writes(self):
        for n in (0, 2, 4, 13):
            t = 48*n
            self.assertEqual(replay(tape(n, "1"))[1],
                             Record(n, "1", 3*n+1, t, t+196, False, (), t+3036, None))

    @skipUnless(EXE.is_file(), "native replay")
    def test_suppressed(self):
        self.assertEqual(replay("100001001", True, "scalar")[1],
                         Record(4, "1", 13, 192, 388, True, (), None, 4372))
