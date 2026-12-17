import unittest

from research.compass_queue.flare_drift.compass_queue_flare_drift import install, observe, rail, replay


class DriftTests(unittest.TestCase):
    def compare(self, word, **kwargs):
        reference = replay(word, backend="python", **kwargs)
        result = replay(word, **kwargs)
        self.assertEqual(result.contacts, reference.contacts)
        self.assertEqual(result.clock, reference.clock)
        return result

    def test_one_unmodified_row(self):
        tapes = {"00": ("00", "0", ""), "01": ("01", "1")*4+("01",),
                 "10": ("10", "00", "0", ""), "11": ("11", "10", "001", "01", "1", "0", "")}
        for word, expected in tapes.items():
            result = self.compare(word)
            self.assertEqual(result.changes, ())
            self.assertEqual(tuple(e.tape for e in result.contacts), expected)
            self.assertEqual(result.first, None if word == "01" else 1194)
            self.assertEqual(result.empty, {"00": 286, "01": None, "10": 287, "11": 858}[word])
            self.assertEqual(install(word).data, word[1]+str(1-int(word[0])))

    def test_arbitrary_repairs(self):
        for bits in ("0011", "010", "10000101"):
            result = self.compare("01", bits=bits)
            self.assertIsNone(result.first)
            for i, b in enumerate(bits):
                pair, singleton = result.contacts[2*i:2*i+2]
                self.assertEqual(pair.tape, "0"+b)
                self.assertEqual(singleton.tape, "1")
                self.assertEqual((pair.rail, singleton.rail), (rail(i), rail(i)+1))
            self.assertEqual(len(result.changes), 2*bits.count("0"))

    def test_following_replacement(self):
        for word in ("00", "10", "11"):
            result = self.compare(word, bits="010001")
            self.assertEqual(result.first, 1194+6*858)
            self.assertEqual(result.contacts[12].tape, word)

    def test_singletons(self):
        for bits in ("", "11", "001", "100101"):
            ordinary = self.compare("00", bits=bits)
            edited = self.compare("00", bits=bits, child=True)
            self.assertEqual(ordinary.contacts[2*len(bits)+1:], edited.contacts[2*len(bits)+1:])
            self.assertEqual(ordinary.clock, edited.clock)
            self.assertEqual(edited.changes[-1], (286*len(bits)+1, rail(len(bits))+1))

    def test_distant_pin(self):
        result = replay("00", bits="1"*29, child=True)
        self.assertEqual(result.first, 1194+29*858)
        self.assertEqual(result.changes, ((286*29+1, 598+286*29),))
        self.assertEqual(result.empty, 286*30)

    def test_inputs(self):
        with self.assertRaises(ValueError):
            replay("111")
        with self.assertRaises(ValueError):
            replay("01", child=True)
        with self.assertRaises(ValueError):
            replay("01", bits="002")
        with self.assertRaises(ValueError):
            observe(0, 1)
