import unittest
from itertools import product

from research.double_relay_bobbin_track.pulse_count.double_relay_bobbin_track_pulse_count import (
    Delivery, X, Y, board, double, encode, mark, receive, records, replay, source,
)


class CountTests(unittest.TestCase):
    def test_literal_generated_ranks(self):
        for bits in product("01", repeat=6):
            tape = encode("".join(bits[:3]), "".join(bits[3:]))
            rank = len(tape)
            packets, writes, hits = "", [], 0
            for a, b in records(tape):
                if b:
                    writes.append((rank+9+2*a, double(X)*a))
                    hits += a
                packets += mark(9+2*a)+"0"*16 if b else "0"*16
                rank += 16*(1+b)
            src = source(tape, 4)
            self.assertEqual(src.packets, packets+mark(15))
            self.assertEqual(src.writes, tuple(writes))
            self.assertEqual(src.banks[0], (0, double(X*(1+hits)+Y)))
            self.assertEqual(src.halted, bool(hits))

    def test_arbitrary_counter_rounds(self):
        for k in range(5):
            n = 2**k
            src = source(encode("1"*n, "1"*n), k+2)
            a, b = 1+n, 1
            for j in range(k+1):
                self.assertEqual(src.banks[j], (0, double(X*a+Y*b)))
                a, b = 5*a//2, 5*b//2
            self.assertTrue(src.banks[k+1][1])
            self.assertEqual(src.banks[k+2][1], "")
        for tape in (encode("", ""), encode("00101", "11010")):
            src = source(tape, 7)
            self.assertFalse(src.halted)
            n = 1
            for bank in src.banks:
                self.assertEqual(bank, (0, double(X*n+Y*n)))
                n = 5*n//2

    def test_independent_physical_pins(self):
        for a, b, c, d in product((0, 1), repeat=4):
            tape = encode(str(a), str(b))
            obs = replay(tape, edits={(0, 0): c, (0, 1): d}, right="011")
            self.assertEqual(obs.generated, ((a, b),))
            self.assertEqual(int(obs.column[507]), c)
            self.assertEqual(obs.alarms, (555,) if c and d else ())
            self.assertEqual(obs.deliveries, (Delivery(460, 555-8*c*d, (a, b), bool(c*d)),))

    def test_every_record_and_rearm(self):
        tape = encode("0111", "1011")
        row = board(tape)
        self.assertEqual((row.start, len(row.data), row.left, row.right),
                         (1-2240*7, 2240*7+2, "10", "0"))
        src = source(tape)
        self.assertEqual(src.writes, ((89, ""), (139, double(X)), (171, double(X))))
        obs = replay(tape, extra=450)
        self.assertEqual(obs.generated, records(tape))
        self.assertEqual(obs.alarms, (2235, 3355))
        self.assertEqual([p.last for p in obs.deliveries], [555, 1675, 2227, 3347])
        self.assertEqual(tuple(p.pair for p in obs.deliveries), records(tape))
        changed = replay(tape, edits={(0, 0): 1, (1, 1): 1, (2, 0): 0})
        self.assertEqual(changed.generated, obs.generated)
        self.assertEqual(changed.alarms, (555, 1675, 3355))
        self.assertEqual([p.last for p in changed.deliveries], [547, 1667, 2235, 3347])

    def test_exact_scalar_cone(self):
        tape = encode("1", "0")
        obs = replay(tape, right="11010")
        raw = list(board(tape, right="11010").cone(0, 4, 580))
        self.assertEqual("".join(str(x[2]) for x in raw), obs.column)
        self.assertEqual((raw[506][3], raw[535][4]), (1, 0))
        self.assertFalse(any(not any(x[:3]) for x in raw))
        self.assertEqual(receive(obs.column[:575]), ())
        self.assertEqual(receive(obs.column[:576]), obs.deliveries)

    def test_silence(self):
        for a, b in (("", ""), ("001", "110"), ("011", "000")):
            tape = encode(a, b)
            obs = replay(tape, extra=700)
            self.assertFalse(obs.alarms)
            self.assertEqual(tuple(p.pair for p in obs.deliveries), records(tape))
            self.assertTrue(all(p.last == p.first+95 for p in obs.deliveries))

    def test_malformed(self):
        with self.assertRaises(ValueError):
            encode("10", "1")
        with self.assertRaises(ValueError):
            board("0"*16)
        with self.assertRaises(ValueError):
            source("0"+encode("0", "1"))
        with self.assertRaises(ValueError):
            replay(encode("1", "1"), edits={(0, 2): 1})


if __name__ == "__main__":
    unittest.main()
