"""All read, no writes. Raw cone and finite command preload."""
import unittest

from research.compass.four_signed.compass_four_signed import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.tern_window.penta_tern_window import compile_prefix, example, replay


class Window(unittest.TestCase):
    def test_prefix(self):
        b, w = example()
        v = compile_prefix(b, w, 14)
        self.assertEqual(len(v), 2310)
        self.assertEqual(compile_prefix(b, w, 4), v[:4*len(b.pins)])
        with self.assertRaises(ValueError):
            compile_prefix(b, w, 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_ordinary(self):
        b, w = example()
        _, out = replay(b, w, 14)
        self.assertEqual([j for j, r in enumerate(out) if r.alarm], [3, 7, 13])
        self.assertEqual(out, list(b.shuttle(w, 14)))
        self.assertEqual(out, b.cone(w, 14)[1])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_west(self):
        b, _ = example()
        for w in ([None], [0], [1], [0, 2]):
            _, out = replay(b, w, 3)
            self.assertEqual(out, list(b.shuttle(w, 3)))
