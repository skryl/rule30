"""Read the control program and test the phase-qualified stop word."""

import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay.head_stream.tag_relay_head_stream import (
    ANCHOR, LENGTH, OFFSET, PERIOD, START, WIDTH, command, dictionary, first_interval,
    measure, program, reference, replay,
)


class Source(unittest.TestCase):
    def test_codes(self):
        self.assertEqual(program("10", 11), (12, 12, 12, 14, 13, 13, 13, 13, 13, 0, 1))
        self.assertEqual(program("", 3), (12, 12, 12))
        codes = program("1100", 500)
        self.assertEqual([i for i, q in enumerate(codes) if q == 9],
                         list(range(15+9, len(codes), 6)))
        self.assertEqual(codes[15+8:-6], codes[15+14:])
        with self.assertRaises(ValueError):
            program("", 0)
        with self.assertRaises(ValueError):
            command(15)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_dictionary(self):
        sp, tm = dictionary()
        self.assertEqual(len(sp), 15)
        self.assertEqual(len(tm), 15)
        self.assertEqual(first_interval(sp), (-68532-START, 5))
        self.assertEqual(first_interval(tm), (68132-ANCHOR-OFFSET, 5))
        a, b = reference(9)
        self.assertEqual((len(a), len(b)), (WIDTH, LENGTH))

    def test_identity_and_reentry(self):
        for i in (0, 4, 7):
            out = measure(tuple(map(command, (14, 13, 9))), i)
            self.assertEqual(out.names, (14, 13, 9))
            self.assertEqual(out.heads, "10"+str(int(i < 4)))
            self.assertEqual(out.fires, (2*PERIOD+ANCHOR,) if i == 4 else ())

    @unittest.skipUnless(os.getenv("TAG_STREAM_FULL"), "set TAG_STREAM_FULL=1 for full columns")
    def test_full(self):
        # The repeated live 001 is cancelled just before a test turn.
        a = replay("111", "11")
        b = replay("111", "11", flip=17)
        self.assertEqual(a.names, b.names)
        self.assertEqual(a.fires, ())
        self.assertEqual(b.fires, (18*PERIOD+ANCHOR,))
        self.assertEqual([t for t, (u, v) in enumerate(zip(a.sensor, b.sensor)) if u != v],
                         [PERIOD*k+1291 for k in range(18, 22)])


if __name__ == "__main__":
    unittest.main()
