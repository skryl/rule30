from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_program import replay as run
from research.bobbin.logic_return.bobbin_logic_return_transfer import (
    LEAVE, PULSE, SELECT, TRIGGER, load, program, replay, store, timer,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class TransferTests(TestCase):
    def test_pad(self):
        decode = (0, 2, 0, 3, 0, 1, 4, 3, 0, 2)
        for n in (0, 1, 4):
            for w, digit in (((0,), 2), (PULSE, 3)):
                padded = tuple(k for i in w for k in ((1,)*(5*n)+(i,)))
                self.assertEqual(drive(decode, padded), (decode, (digit,)))

    def test_live_transfer(self):
        s = State(4, (1, 2, 4, 3))
        for x, y, j in ((1, 2, 0), (2, 3, 1), (1, 4, 4)):
            p, d = drive((4,)*(15*j), timer(y))
            self.assertEqual(p, (4,)*(15*j))
            self.assertEqual(drive((4,)*(15*(y-j)), d), ((4,)*(15*(y-j)), TRIGGER))
            padded = tuple(k for i in store(s) for k in ((1,)*(5*j)+(i,)))
            actual = run(*load(s, x, y), 15*j)
            self.assertEqual(actual.cursor, 4)
            self.assertEqual(actual.highs, d+(1,)*(5*(x+j))+(4,)+padded)

    def test_any_exit(self):
        for p in range(5):
            s = State(p, (4, 0, 1, 2, 3))
            r = run(*load(s, 1, 2), 41)
            self.assertEqual((r.cursor, r.highs), (p, (4,)*16+s.ones))
            q = (p+1) % 5
            self.assertEqual(drive(SELECT+(q,), (4,)*5), (SELECT+(q,), (p,)))
            self.assertEqual(drive(SELECT+(q,), (4,)), (LEAVE+(q,), ()))
        s = State(4, (1, 0))
        actual = run(*load(program(2, s), 2, 1), 57)
        self.assertEqual((actual.cursor, actual.highs), (4, (2, 2, 2, 1, 0)))

    def test_mask(self):
        for x, y, mask, target in (
            (2, 3, 1, (1318264, 521673414, 93, 521673294, 'no highs')),
            (1, 3, 1, (1318239, 521669339, 93, 521669149, 'growing')),
            (2, 3, 16, (1321674, 523075564, 93, 523075394, 'growing')),
            (0, 0, 31, (1259949, 10778245, 48, 10778244, 'no highs')),
        ):
            self.assertEqual(replay(mask, x, y)[:5], target)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(32, 0, 0)
        with self.assertRaises(ValueError):
            replay(1, 0, -1)
        with self.assertRaises(ValueError):
            load(State(5, ()), 0, 0)
