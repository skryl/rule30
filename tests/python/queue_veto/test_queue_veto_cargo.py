from unittest import TestCase

from research.queue_veto.cargo.queue_veto_cargo import appointments, pair, respond, schedule, strip


class Cargo(TestCase):
    def test_source(self):
        self.assertEqual(pair(""), (("1000100010001000", "0000", 2153947),
                                    ("1000100010000100", "0001", 3194331)))
        for b in range(2):
            data = "101"*20
            cells, payload, _ = schedule(data, b)
            self.assertEqual(payload, "001000000010"*20+"000"+str(b))
            self.assertEqual(len(cells), 4*len(payload))

    def test_common_dates(self):
        self.assertEqual(appointments(0),
                         (220173429582624, {("", 0): 102218592, ("", 1): 68926304}))
        for n in range(1, 6):
            date, strides = appointments(n)
            self.assertEqual(len(strides), 2 << n)
            self.assertEqual(date % 64, 32)
            self.assertNotEqual(date % 13, 0)
            for (w, b), stride in strides.items():
                self.assertEqual(schedule(w, b)[2]*stride, date)

    def test_moving_strip(self):
        # Reduced rank, for a short check of the independent strip code.
        self.assertEqual(strip(7, 11, 317), (-20, "0011010101001110110010001"))

    def test_return(self):
        # Recorded by python3 -m research queue_veto_cargo, at rank 20.
        suffix = "01101011010001100111011110111101101010011111110011110010001"
        for backend in ("auto", "python"):
            self.assertEqual(respond(suffix, 0, backend)[1:], (330, 331))
            self.assertEqual(respond(suffix, 1, backend)[1:], (None, None))
            self.assertEqual(respond(suffix, 0, backend, veto=True)[1:], (None, None))

    def test_domain(self):
        with self.assertRaises(ValueError):
            schedule("100x", 1)
        with self.assertRaises(ValueError):
            schedule("", 2)
        with self.assertRaises(ValueError):
            appointments(-1)
        with self.assertRaises(ValueError):
            respond("1", 1, veto=True)
