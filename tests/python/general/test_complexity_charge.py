from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import charge
from research.general.complexity.succinct import Copies, Join, Lit, bit, encode, prefix
from research.general.orbits.orbits import EXE, first, sample


class ChargeTest(TestCase):
    def test_address(self):
        for k in range(8):
            for digits in product("01", repeat=k):
                a = "".join(digits)
                w = charge.address(a)
                self.assertEqual(w.width, (1 << k)-1)
                self.assertEqual(len(encode(w)), k*k+12*k+5)
                self.assertEqual(prefix(w, w.width).count("1"), int(a or "0", 2))

    def test_long(self):
        i = (1 << 154)+23
        v = Join(Copies(i, Lit("0")), Lit("10"))
        u = Copies(1 << 175, Lit("1100"))
        m = charge.Machine((v, u), f"{i:b}")
        self.assertEqual(m.w.width, (1 << 155)-1)
        j = m.padding+i
        self.assertEqual(m.symbol(j), (1, bit(u, i)))
        self.assertEqual(m.symbol(j+1), (0, bit(u, i+1)))
        for k in (j-1, j, j+1, j+17):
            block = charge.plate((bit(v, k-m.padding), bit(u, k-m.padding)))
            for r in (0, 7332, 7333, 14665, 14666, 29331):
                self.assertEqual(m.at(-2-m.block*k-r), int(block[(k % 29)*m.block+r]))
        self.assertEqual(m.at(-2-m.margin), m.at(-2-m.margin-850628))
        self.assertEqual(m.at(19+715*m.pins.width), m.at(54+715*m.pins.width))
        self.assertEqual(m.at(8+715*m.pins.width), 0)

    def test_row(self):
        rng = Random(7714)
        for tables in ((Lit("011"),), (Lit("100"), Lit("001"))):
            for fire in (False, True):
                m = charge.Machine(tables, "1", fire)
                row = m.row()
                self.assertEqual(len(row.left), 425314*len(tables))
                self.assertEqual(len(row.right), 35)
                self.assertEqual(row.start, -1-m.margin)
                end = row.start+len(row.data)
                for p in [*range(row.start-20, row.start+20), *range(-32, 32),
                          *range(end-40, end+45)]+[rng.randrange(row.start, end) for _ in range(100)]:
                    self.assertEqual(m.at(p), row[p])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_single(self):
        self.assertEqual(charge.Machine((Lit("1"),), "").replay()[1:],
                         (1025, ["1", "0", "0"]))
        self.assertEqual(charge.Machine((Lit("1"),), "", False).replay()[1:], (None, []))
        self.assertEqual(charge.Machine((Lit("10"),), "1").replay()[1:],
                         (397007, ["0", "1", "1"]))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_stream(self):
        m = charge.Machine((Lit("1001"), Lit("0010")), "")
        engine, t, reads = m.replay(rounds=5)
        self.assertEqual(t, 1025)
        x = m.row()
        for j, expected in enumerate("01001"):
            a, signal, b = reads[3*j:3*j+3]
            self.assertEqual((a, b), (expected, expected))
            event = t+21618*j+10780
            self.assertEqual(signal == charge.balance.ALARM, expected == "1")
            if expected == "1":
                self.assertEqual(first(x, charge.balance.ALARM, event, engine,
                                       site=-4366-7714*j)[1], event)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_race(self):
        tables = (Lit("0011"), Lit("0110"))
        m = charge.Machine(tables, "")
        for j, k in enumerate((0, 1, 2, 1, 0)):
            self.assertEqual(m.race(j)[1], (11805+21618*j+29*k, k))
        self.assertIsNone(charge.Machine(tables, "", False).race()[1])
        with self.assertRaises(ValueError):
            m.race(-1)
        with self.assertRaises(ValueError):
            charge.Machine(tables[:1], "").race()

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_contacts(self):
        for a, b in product(range(2), repeat=2):
            m = charge.Machine((Lit(str(a)), Lit(str(b))), "")
            digits = f"0{a ^ b}{a & b}"
            gates = "".join(str((i >> (3-2*a-b)) & 1) for i in range(16))
            self.assertEqual(m.gates()[1], (a+b, gates, [digits, str(a | b), str(a ^ b),
                                                         str(1-(a | b))]))
            self.assertEqual(m.half()[1], [digits+str(1-(a | b)), str(a | b)])

    def test_carry_loader(self):
        k = (1 << 129)+33
        addresses = "10"*85
        for tables in [(Lit(""), Lit("")), (Copies(1 << 185, Lit("10")), Lit("011"))]:
            m = charge.Machine(tables, addresses)
            for c in (0, 1):
                z = charge.Addition(m, k, c)
                self.assertEqual(len(z.code()), sum(len(encode(v)) for v in tables)
                                 +len(addresses)+2*(k.bit_length()-1)+4)
                x, bits = z.change
                for p in (x-1, x+2, -1, 0, 1):
                    self.assertEqual(z.at(p), m.at(p))
                self.assertEqual([z.at(p) for p in (x, x+1)], list(map(int, bits)))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_add(self):
        m = charge.Machine((Lit("0011"), Lit("0101")), "")
        for j, high in enumerate((0, 1, 1, 2, 0)):
            for c in (0, 1):
                z = charge.Addition(m, j, c)
                self.assertEqual(z.replay()[1:], (1025, high+c))
        z = charge.Addition(charge.Machine((Lit(""), Lit("")), ""), 0, 0)
        x = z.change[0]
        row = z.row()
        self.assertEqual(row.start, -850629)
        for p in (row.start-1, row.start, row.start+1, *range(x-8, x+8), -1, 0, 19):
            self.assertEqual(z.at(p), row[p])
        with self.assertRaises(ValueError):
            charge.Addition(m, 0, 2)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_later_signal(self):
        m = charge.Machine((Lit("001"), Lit("001")), "")
        x = charge.Addition(m, 0, 0).row()
        ports = [(11805+21618+29*i, -4366-7714+29*i, 12) for i in range(3)]
        self.assertEqual(sample(m.row(), ports)[1][0], charge.balance.ALARM)
        self.assertNotIn(charge.balance.ALARM, sample(x, ports)[1])
