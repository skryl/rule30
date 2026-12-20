from itertools import product
from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_roll as lib
from research.general.orbits.orbits import EXE


class Clock(TestCase):
    def test_sections(self):
        root = Path(__file__).resolve().parents[3]
        proof = root / "Rule30/LampStopBorrowToggleContactOctetFieldRollCheck.lean"
        expected = "".join(f"  | {i} => {v:#x}\n" for i, v in enumerate(lib.sections()))
        self.assertIn(expected, proof.read_text())

    def test_exterior(self):
        a = lib.layout(0, 0)
        for x, y, d in product(range(2), repeat=3):
            b = lib.layout(x, y, d)
            self.assertEqual((a.start, a.right, a.left), (b.start, b.right, b.left))
            self.assertEqual({i+a.start for i, (u, v) in enumerate(zip(a.data, b.data, strict=True))
                              if u != v}, {j for j, z in [(4, x), (5, y), (0, d)] if z})


@skipUnless(EXE.is_file(), "build orbit_fast")
class Gate(TestCase):
    def test_cycle(self):
        for x, y in product(range(2), repeat=2):
            d = x ^ y
            _, rows = lib.observe(lib.layout(x, y, d, "110"), 2)
            self.assertEqual([s.tick for s in rows], [1, 196609, 393217])
            self.assertTrue(all(s.control == int(not (x or y)) for s in rows))
            for p, q in zip(rows, rows[1:]):
                self.assertEqual(q.data, p.data ^ p.control)
                amount = (1 if p.data else -1) if p.control else 2
                self.assertEqual(q.pair, (p.pair+amount) % 4)
            self.assertEqual(rows[2].pair, rows[0].pair)
            self.assertEqual(rows[2].output, rows[0].output ^ (x == y))

    def test_interventions(self):
        row = lib.layout(0, 0)
        _, natural = lib.observe(row, 2)
        self.assertEqual(natural, [(1, 1, 0, 0, 0), (196609, 1, 1, 3, 1),
                                   (393217, 1, 0, 0, 1)])
        _, gated = lib.observe(row, 1, edits=[(0, 3)])
        self.assertEqual(gated[1].data, 0)
        self.assertEqual(gated[1].control, 0)
        _, first = lib.observe(row, 1, edits=[(0, 0)])
        self.assertEqual(first[1].pair, natural[1].pair ^ 2)
        _, second = lib.observe(row, 2, edits=[(1, -2)])
        self.assertEqual(second[:2], natural[:2])
        self.assertNotEqual(second[2].output, natural[2].output)


if __name__ == "__main__":
    main()
