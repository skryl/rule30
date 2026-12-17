import unittest
from itertools import product

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_hub.cyclic_scan_hub import Board, Plan, gates, layout, prepare, replay, seed, windows
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


FULL = Plan("101", ((6, 1),), (("nor", 0), ("keep", 0)))


def check_chain(plan, d, target="1110000111010", tail="0", edits=()):
    x = prepare(plan, target)
    q = Board(0, 0, -plan.shift-31, 0, plan.ticks, 0)
    points, flip = windows(q, plan)
    end = (plan.ticks, -plan.shift-len(target), len(target)+1)
    keys = sorted(points | {end})
    _, views = sample(Row(x+str(d), -len(x), "101", tail), keys, "python",
                      flips=[flip[k] for k in edits])
    rows = dict(zip(keys, views))
    columns, braids, relays, contact = gates(plan, rows, 0, 0, d, edits)
    return columns, rows[end], contact


class HubTest(unittest.TestCase):
    def test_columns(self):
        found = set()
        for d, b, a, v in product(range(2), repeat=4):
            edits = [k for k, u in zip(("early0", "late0"), (a, v)) if u]
            cols, raw, contact = check_chain(Plan(str(b)), d, tail="11100101", edits=edits)
            t, i, trace = cols[0]
            self.assertEqual((t, i), (0, -7))
            self.assertEqual(trace[6:9], "110")
            if not edits:
                found.add(trace[2]+trace[9])
            self.assertEqual(contact, 1 ^ d ^ b ^ a ^ v)
            self.assertEqual(raw, "1110000111010"+str(contact))
        self.assertEqual(found, {"00", "01", "10", "11"})

    def test_operator_tables_and_tail(self):
        rounds = (("keep", 0), ("imply", 0), ("nor", 0), ("or", 0))
        for d, b in product(range(2), repeat=2):
            ops = tuple((i, b) for i in range(16))
            plan = Plan("010011", ops, rounds)
            for tail in ("0", "10111"):
                target = "11001110101001100010"
                _, raw, contact = check_chain(plan, d, target, tail)
                self.assertEqual(raw, target+str(contact))
                self.assertEqual(contact, 0)
            for f in range(16):
                plan = Plan("", ((f, b),), rounds)
                self.assertEqual(check_chain(plan, d)[-1], 1 ^ ((f >> (2*d+b)) & 1))

    def test_all_time(self):
        z = replay("", FULL, backend="python")
        self.assertIsNone(z.first)
        self.assertEqual(z.through, 15673)
        for key in ("scan", "early1", "late1", "saved0", "live0", "live1"):
            z = replay("", FULL, edits=(key,))
            self.assertEqual(z.first, 15673)
            self.assertEqual([w for _, w, _ in z.commands], ["1", "10", "0", ""])
        z = replay("", FULL, edits=("early2", "late2"))
        self.assertIsNone(z.first)
        self.assertEqual(replay("", FULL, priority=True).first, 15647)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_live(self):
        q = layout(1, FULL)
        self.assertEqual(seed("1", FULL).data[:q.width], seed("0", FULL).data[:q.width])
        z = replay("1", FULL)
        self.assertEqual((q.origin, q.decision, z.first), (143397, 14615, 465603))
        self.assertEqual([v for _, _, v in z.columns], ["0010111100", "0001001100", "0010111101"])
        self.assertEqual(z.relays[-1][-1], 1)
        self.assertIsNone(replay("0", FULL).first)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prepare(FULL, "01")
        with self.assertRaises(ValueError):
            Plan("", ((16, 0),))
        with self.assertRaises(ValueError):
            Plan("", (), (("or", 2),))
        with self.assertRaises(ValueError):
            replay("", FULL, edits=("live2",))


if __name__ == "__main__":
    unittest.main()
