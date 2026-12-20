"""Short finite analogues of the bank words and the diagnostic injection."""
from itertools import product
import unittest

from research.bobbin.relay.bobbin_relay_bank import OPERATIONS, layout, trace
from research.general.orbits.orbits import sample


class Bank(unittest.TestCase):
    def test_all_unary_pairs(self):
        for a, b in product(OPERATIONS, repeat=2):
            _, (first, second) = trace(a+b)
            changed = first[0] != second[0]
            self.assertEqual(changed, a in "IN" and b in "NH")

    def test_every_bank_word(self):
        bank = set()
        for bits in product("01", repeat=4):
            word = "".join(bits)
            _, states = trace(word)
            self.assertEqual(layout(word).row.data[0], str(1-int(bits[0])))
            bank.add(states[-1])
            for k in range(1, 4):
                self.assertEqual(states[k][-1], bits[k])
                self.assertEqual(states[k][:-1],
                                 "".join(str(int(a)^int(bits[k])) for a in states[k-1]))
        self.assertEqual(len(bank), 16)

    def test_cross_register_effect(self):
        for bits in product("01", repeat=4):
            word = "".join(bits)
            _, b, c, d = map(int, bits)
            normal = trace(word)[1][-1]
            revised = trace(word, flip=(2, 2))[1][-1]
            self.assertEqual([i != j for i, j in zip(normal, revised)],
                             [bool(not b or c or d), bool(c and not d), True, False])

    def test_only_one_raw_cell_per_incoming_bit(self):
        base = layout("0000")
        for i in range(4):
            revised = layout("0"*i+"1"+"0"*(3-i))
            self.assertEqual([j for j, (a, b) in enumerate(zip(base.row.data, revised.row.data))
                              if a != b], [base.ports[i]])

    def test_diagnostic_injection_at_every_tick(self):
        base = layout("1011")
        start = base.ticks[2]
        ports = base.ports[:3]
        windows = [(t, t+i, 1) for t in range(start+1, base.ticks[-1]+1) for i in ports]
        traces = []
        for mask in product((False, True), repeat=3):
            changes = [(start, start+i) for i, bit in zip(ports, mask) if bit]
            _, bits = sample(base.row, windows, flips=changes)
            traces.append(["".join(bits[i:i+3]) for i in range(0, len(bits), 3)])
        for at_tick in zip(*traces):
            self.assertEqual(len(set(at_tick)), 8)
        self.assertNotEqual(trace("1011")[1][-1], trace("1011", flip=(2, 2))[1][-1])

    def test_reject(self):
        for s in ("010", "000L", "I", "IHN"):
            with self.assertRaises(ValueError):
                layout(s)
        with self.assertRaises(ValueError):
            trace("0010", flip=(1, 2))


if __name__ == "__main__":
    unittest.main()
