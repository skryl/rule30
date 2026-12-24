"""Scalar boundary search and an independently evolved sharp example."""

from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rail_lock as lock
from research.general.orbits.orbits import EXE


WORD = int(
    "20438494a0fabd81f15499fb926f9e1dcd491c850fc689c8ed6095acff7e577ec7fcdfee1656"
    "512161b827244a015cd27035e8819a3d951615a695ba2973f29ca1745f30fbc1b3651fb1cf44"
    "0d987bc9d6fff906b2a7f2453c4ed952f06da9533ad923df18154df0be806948d7b75", 16)
WITNESS = lock.Witness(883, WORD, 131)


class RailLock(TestCase):
    def test_rail(self):
        port = lock.rim.MODE
        for j in range(293):
            port, closed = lock.advance(port, (lock.rim.CELL >> j) & 1)
            self.assertTrue(closed)
            self.assertNotEqual(port[:29], port[29:])
        self.assertEqual(port, lock.rim.MODE[9:]+lock.rim.MODE[:9])
        with self.assertRaises(ValueError):
            lock.advance("2"*29, 1)

    def test_patch(self):
        x, y = lock.board(), lock.board(WITNESS)
        self.assertEqual([x[-i] for i in range(1, 132)], [y[-i] for i in range(1, 132)])
        self.assertNotEqual(x[-132], y[-132])
        for i in (-34000, -16994, -885, -884, 0, 16993, 20000):
            self.assertEqual(x[i], y[i])
            self.assertEqual(x[i], x[i+16994])

    def test_scalar(self):
        self.assertEqual(lock.replay(WITNESS, "python")[1:], (883, [True, False]))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_native(self):
        self.assertEqual(lock.replay(WITNESS)[1:], (883, [True, False]))

    @skipUnless(environ.get("RULE30_RAIL_LOCK") == "1", "set RULE30_RAIL_LOCK=1 for full search")
    def test_exhaustive(self):
        self.assertEqual(lock.alternative(), WITNESS)
        self.assertEqual(lock.explore(), (103817, 103816, ((293, 0, 9), (803, 495, 32))))


if __name__ == "__main__":
    main()
