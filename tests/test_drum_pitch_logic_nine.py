import unittest
from collections import deque
from itertools import product

from research.drum.pitch_logic_nine.drum_pitch_logic_nine import MODES, TICKS, Card, Nine, assisted, from_row, payload, ray, replay, service
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta.triad.penta_triad import base, visit


class NineTests(unittest.TestCase):
    def test_all_cards(self):
        for mode, toggle, side in product(MODES, (False, True), range(3)):
            card = Card(mode, toggle, side)
            self.assertEqual(len(card.commands()), 162)
            for b, q in product(range(2), repeat=2):
                _, data, after = replay(card, b, q)
                self.assertEqual(after, q ^ (toggle & b))
                self.assertEqual(data.reports, str(int(mode == "stop" and b and not q))+"0"*8)
                self.assertFalse(any(v == "1" and i % 3 != side for i, v in enumerate(data.sends)))
                if not b:
                    self.assertEqual(data.sends, "0"*9)

    def test_choice(self):
        card = Card("choose", False, 1)
        self.assertEqual(replay(card, 1, 0)[1].sends, "000000010")
        self.assertEqual(replay(card, 1, 1)[1].sends, "000010000")
        self.assertEqual(replay(card, 1, 1, right="0011101011")[1:], replay(card, 1, 1)[1:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar(self):
        card = Card("triple", True, 2)
        self.assertEqual(replay(card, 1, 1, "scalar")[1:], replay(card, 1, 1)[1:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_feedback(self):
        # Dense assisted history. Three returns at 1,4,7. The first and
        # second change the register, so only the last visit reports.
        program = [Card("triple", False, 0), Card("oneLow", True, 1)] + [Card("stop", True, 2)]*6
        data = assisted(program, 1, {0})
        self.assertEqual([r.incoming for r in data], [1, 1, 0, 0, 1, 0, 0, 1])
        self.assertEqual([r.phase for r in data], [0, 0, 1, 1, 1, 0, 0, 0])
        self.assertEqual(data[0].sends, "100100100")
        self.assertEqual(data[1].sends, "000000010")
        self.assertEqual("".join(r.reports for r in data), "0"*63+"1"+"0"*8)
        quiet = assisted(program, 1, set())
        self.assertFalse(any("1" in r.reports+r.sends for r in quiet))

    def compare_service(self, program, x, y, count):
        code = Nine(program)
        word = base(encode(0, x, y))
        expected = deque(word)
        phase, last = False, -1
        hits = []
        events = list(service(code, 0, x, y, count))
        self.assertEqual(len(events), count)
        for i, e in enumerate(events):
            a = expected.popleft()
            self.assertEqual(e.token, a)
            self.assertGreater(e.slot, last)
            last = e.slot
            if i < len(word):
                self.assertEqual(e.slot, code.period*(len(word)+i)+code.root(a))
            phase, children, hit = visit(program, phase, a)
            sent = tuple(c for c in children if c is not None)
            expected.extend(sent)
            self.assertEqual(tuple(code.read(j)[0] for j in e.sent), sent)
            self.assertEqual(e.phase, phase)
            self.assertEqual(e.alarm, TICKS*e.slot+125 if hit else None)
            if hit:
                hits.append(i)
        return hits

    def test_transfer(self):
        self.assertEqual(self.compare_service(TRANSFER, 1, 0, 125), list(range(78, 125)))

    def test_running(self):
        self.assertEqual(self.compare_service((("decX", 0, 0),), 0, 1, 130), [])

    def test_rays(self):
        for bits in ("", "1", "00101", "11111"):
            east = payload(bits)
            self.assertEqual(len(east), 6*len(bits))
            dates = [ray(j) for j in range(1, len(bits)+4)]
            self.assertEqual("".join(sample(Row(east, 5), dates)[1]), bits+"000")
            for j, (t, x, _) in enumerate(dates, 1):
                self.assertEqual(x+972*j+1, TICKS*j-t)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_from_row(self):
        program = [Card("stop", True, 1)]*6
        raw, history = from_row(program, 1, payload("1011"))
        self.assertEqual("".join(raw), "010110")
        self.assertEqual([i for i, d in enumerate(history) if "1" in d.reports], [1, 4])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(Card("stop", True, 3), 0, 0)
        with self.assertRaises(ValueError):
            assisted([Card("skip", False, 0)], 0, {0})


if __name__ == "__main__":
    unittest.main()
