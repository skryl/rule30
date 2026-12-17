import unittest

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.tempo.field_carry_phase import compass_bell_crest_tempo_field_carry_phase as phase
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class PhaseTests(unittest.TestCase):
    def test_source(self):
        for word in words(5):
            tape = phase.literal(word)
            expected = tuple((6, int(b)) for b in word)+((8, 1),)
            self.assertEqual(phase.configure(tape), expected)
            commands = phase.source(word)
            self.assertEqual(commands[-1], (11+16*len(word)-4*word.count("1"),
                                             3+4*(word.count("1")%2), 1))
            for i in range(len(commands)):
                variant = phase.source(word, i)
                for j, (t, p, b) in enumerate(commands):
                    self.assertEqual(variant[j], (t, p ^ (4 if j >= i else 0), b))

    def test_padding_and_family(self):
        for k in (127, 128, 255, 256):
            deck = phase.configure(phase.literal("1"*k))
            self.assertEqual(len(deck), k+k//128+1)
            self.assertEqual(deck[:k//128], ((12, 0),)*(k//128))
        for n in range(5):
            for k in range(n+1):
                word = "1"*(2*k+1)+"0"*(2*(n-k))
                self.assertEqual(phase.source(word)[-1], (32*n+23-8*k, 7, 1))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_six_cases_and_each_change(self):
        for word in ("", "00101", "101", "0111"):
            ordinary = phase.replay(word, short=True)
            self.assertEqual(ordinary.key, word.count("1")%2)
            for i in range(len(word)+1):
                edited = phase.replay(word, edit=i, short=True)
                self.assertNotEqual(ordinary.key, edited.key)
                for j, (t, z, p, b) in enumerate(ordinary.contacts):
                    u, y, q, c = edited.contacts[j]
                    self.assertEqual((z, q, c), (y, p ^ (4 if j >= i else 0), b))
                    self.assertEqual(abs(t-u), 2 if j > i else 0)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_heartbeat(self):
        for edit, lost in ((None, 92054), (0, None), (1, None), (2, None)):
            r = phase.replay("10", edit=edit)
            self.assertEqual((r.missing, r.alarm), (lost, lost and lost+1))
        self.assertEqual(phase.replay("11", edit=1).missing, 92054)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs fast tools")
    def test_raw_changes(self):
        cards = phase.configure(phase.literal("1"))
        for index in (0, 1):
            for e in (0, 1):
                r = carry.replay(0, cards, edit=(index, e, 1-e))
                self.assertIsNone(r.missing)
        r = carry.replay(0, cards, edit=(0, 1, 1))
        self.assertEqual(r.missing, 61474)
