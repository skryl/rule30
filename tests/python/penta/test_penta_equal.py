import unittest

from research.flare.pin.flare_pin import place
from research.penta.equal.penta_equal import DATE, INPUTS, halts, payload, pool, search, seed, visits


class Equality(unittest.TestCase):
    def test_all_inputs_and_counterfactuals(self):
        for raw in INPUTS:
            self.assertEqual(halts(raw), raw[0] == raw[1])
            if "1" in raw:
                generated = "1"*raw.count("1")
                self.assertEqual(halts(generated, 2), halts(raw))
                self.assertNotEqual(halts("0"+generated[1:], 2), halts(raw))

    def test_ordinary_encoder_and_visits(self):
        self.assertEqual([seed(r) for r in INPUTS], [2, 18, 16, 0])
        self.assertEqual(len(set(map(payload, INPUTS))), 4)
        expected = {"00": None, "01": 3800, "10": 2776, "11": 27352}
        for raw in INPUTS:
            self.assertEqual(len(payload(raw)), 38)
            records = visits(pool(raw), raw, 8)
            self.assertEqual("".join(b for k, _, _, b in records if k == "head"), raw)
            self.assertEqual(sum(k == "mask" for k, *_ in records), raw.count("1"))
            t = expected[raw]
            if t:
                self.assertEqual(records[-1], ("generated", t, t+17, "1"))
            else:
                self.assertEqual(len(records), 2)
        with self.assertRaises(ValueError):
            seed("1")

    def test_receiver(self):
        self.assertEqual(place(DATE), 4662920)
        self.assertEqual(DATE+2*place(DATE)-3, 9471545)
        self.assertEqual(search(54000, all_dates=True), [])
        self.assertEqual(search(DATE), [DATE])


if __name__ == "__main__":
    unittest.main()
