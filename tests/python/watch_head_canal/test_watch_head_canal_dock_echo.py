from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE

from research.watch_head_canal.dock_echo.watch_head_canal_dock_echo import install, ordinary, tick, verify


class Echo(TestCase):
    def test_shared(self):
        data = install("1").data
        for word in ("100", "10000", "100000", "1"+"0"*99):
            self.assertEqual(install(word).data, data)

    def test_child(self):
        for j, word in enumerate(("1", "100", "10000")):
            visits = verify(word)
            self.assertEqual(len(visits), j+1)
            self.assertTrue(visits[-1].generated)
            self.assertEqual(visits[-1].tick, tick(len(word))+(0, 432, 28080)[j])
            self.assertEqual(visits[-1].head, 1)

    def test_line(self):
        for a, b, c in product("01", repeat=3):
            word = "1"+a+"0"+b+"0"+c+"00"*7
            contacts = verify(word)
            self.assertEqual(len(contacts), (a+b+c+"1").index("1")+1 if "1" in a+b+c else 3)
            self.assertEqual(contacts[-1].head, int("1" in a+b+c))
            self.assertFalse(any(x.generated for x in contacts))

    def test_ordinary(self):
        for word, t in (("1", 610), ("100", 39346), ("110", 38914)):
            self.assertEqual(ordinary(word), t)
            self.assertIsNone(ordinary(word, True))

    @skipUnless(EXE.is_file(), "use the packed detector for 2.5 million ticks")
    def test_last_generated(self):
        self.assertEqual(ordinary("10000"), 2518450)
        self.assertIsNone(ordinary("10000", True))

    def test_reject(self):
        for w in ("", "0", "10", "101", "1000000", "10000001"):
            with self.assertRaises(ValueError):
                install(w)
