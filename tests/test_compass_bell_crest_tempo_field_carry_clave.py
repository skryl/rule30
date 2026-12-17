import unittest

from research.tempo.field_carry_clave import compass_bell_crest_tempo_field_carry_clave as clave
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class ClaveTests(unittest.TestCase):
    def test_small(self):
        for w in words(5):
            for redundant in (False, True):
                k = w.find("1")
                r = clave.replay(w, guarded=redundant, backend="python")
                self.assertEqual(r.first_flag, None if k < 0 else 44+14*k)
                self.assertEqual(r.site_24, None if k < 0 else 48+14*k)
                self.assertEqual(r.first_heads, None if k < 0 else 64*(len(w)+2+k)+65)

    def test_install(self):
        word = "10"*91
        zero = clave.install("0"*len(word))
        live = clave.install(word)
        self.assertEqual(live.left, zero.left)
        self.assertEqual(live.right, "0")
        self.assertLessEqual(len(live.data), 14*len(word)+770)
        self.assertEqual([i for i in range(31, live.start-729, -1) if live[i] != zero[i]],
                         [-24-14*i for i, b in enumerate(word) if b == "1"])

    def test_mute(self):
        for first, second in (((3,), ()), ((), (3,)), ((3,), (3,))):
            r = clave.replay("001", guarded=True, first=first, second=second, extra=100)
            self.assertEqual(r.site_24, 76 if first == second else None)
            self.assertEqual(r.first_append, 245)
            self.assertEqual(r.first_heads, 513)
        r = clave.replay("001101", guarded=True, first=(3,), second=(4,))
        self.assertEqual((r.site_two, r.first_flag, r.site_24), (96, 114, 118))

    def test_mark(self):
        for w in ("001", "000"):
            r = clave.replay(w, invert=3)
            self.assertEqual(r.first_flag, None if w == "001" else 72)
            self.assertEqual(r.site_24, None if w == "001" else 76)

    @unittest.skipUnless(EXE.is_file(), "needs the fast sampler")
    def test_late(self):
        w = "0"*4096+"1"
        r = clave.replay(w, extra=0)
        self.assertEqual((r.site_two, r.first_flag, r.site_24), (57370, 57388, 57392))
        self.assertIsNone(clave.replay("0", extra=4096).first_flag)
        r = clave.replay("1"*256, guarded=True, first=range(1, 256, 2), second=range(2, 256, 2))
        self.assertEqual(r.site_24, 3618)
