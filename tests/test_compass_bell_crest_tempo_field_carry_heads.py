import unittest

from research.tempo.field_carry_heads import compass_bell_crest_tempo_field_carry_heads as heads
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class HeadTests(unittest.TestCase):
    def test_source(self):
        for word in words(5):
            tape = heads.literal(word)
            self.assertEqual(len(tape), 64*len(word)+32)
            self.assertEqual(heads.configure(tape), tuple((6, int(b)) for b in word)+((8, 1),))
            commands = heads.source(word)
            self.assertEqual(len(commands), len(word)+1)
            for i, (t, p, a, q, b) in enumerate(commands):
                self.assertEqual(a, word[:i].count("1")%2)
                self.assertEqual(b, int((word+"1")[i]))
                self.assertEqual(p, 8+16*a+3*int(i == len(word)))
                self.assertEqual(q, p+1)
                self.assertEqual(t, 96*len(word)+72 + 32*i-16*word[:i].count("1")
                                 + 3*int(i == len(word)))

    def test_leading_zeros(self):
        for m in (9, 10, 116, 117, 128):
            cards = heads.configure(heads.literal("1"*m))
            n = m+m//10
            self.assertEqual(len(cards), n//128+n+1)
            self.assertEqual(cards[:n//128], ((12, 0),)*(n//128))
            self.assertEqual(cards[n//128:-m-1], ((6, 0),)*(m//10))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_both_heads(self):
        for word in ("", "00101", "111", "1101100110"):
            original = heads.replay(word, short=True)
            self.assertEqual(original.key, word.count("1")%2)
            for tap in ("head", "class", "phase", "second"):
                for i in range(len(word)+1):
                    r = heads.replay(word, edit=i, tap=tap, short=True)
                    for j in range(i+1, len(word)+1):
                        self.assertNotEqual(r.launches[j][4], original.launches[j][4])
                        self.assertEqual(abs(r.launches[j][1]-original.launches[j][1]), 2)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_stationary(self):
        r = heads.replay("10")
        self.assertEqual((r.missing, r.alarm), (92054, 92055))
        for tap in ("head", "class", "phase", "second"):
            q = heads.replay("10", edit=0, tap=tap)
            self.assertEqual((q.missing, q.alarm), (None, None))
            self.assertEqual([z[1] for z in q.launches], [1103, 2771, 4439])
        self.assertEqual(heads.replay("11", edit=1).missing, 92054)
