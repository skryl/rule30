import unittest

from research.compass_queue.flare_late import compass_queue_flare_late as late
from research.general.rule30.rule30 import words


class Late(unittest.TestCase):
    def test_source(self):
        for word in words(9):
            mark = late.first_mark(word)
            if "1" not in word:
                self.assertIsNone(mark)
                continue
            i, t, tape = mark
            self.assertTrue(tape.startswith("1"))
            self.assertEqual(i % 2, 1)
            self.assertLessEqual(i, len(word)+1-len(word)%2)
            self.assertLess(t, 483+312*late.wait(len(word)))
        self.assertEqual(late.first_mark("1"), (1, 98, "1"))
        self.assertEqual(late.first_mark("10"), (3, 7090, "1"))

    def test_inputs(self):
        for word in words(6):
            self.assertEqual(late.payload(word), late.payload(word[:2]))
            self.assertEqual(late.commands("00"+word), late.commands("11"+word))
            self.assertEqual(late.payload("0"+word)^late.payload("1"+word), 1 << 66)
            for a in "01":
                self.assertEqual(late.payload(a+"0"+word)^late.payload(a+"1"+word), 1 << 59)

    def test_singletons(self):
        ops = late.commands("10")
        rows = [late.encode(ops, w, through=59440) for w in ("00", "10", "01", "11")]
        x = rows[0]
        for y, diff in zip(rows[1:], [[29532], [29525], [29525, 29532]], strict=True):
            self.assertEqual((x.left, x.start, x.right), (y.left, y.start, y.right))
            self.assertEqual([x.start+i for i, (a, b) in enumerate(
                zip(x.data, y.data, strict=True)) if a != b], diff)

    def test_generated(self):
        for word in ("", "0", "1", "01", "11"):
            for edit in (False, True):
                _, trace, first = late.check(word, edit=edit)
                live = "1" in word[int(edit):]
                self.assertEqual(trace, (0 if live else 2,))
                self.assertEqual(first, 59415 if live else None)

    def test_preserved(self):
        _, trace, first = late.check("101", edit=True)
        self.assertEqual((trace[0], trace[-1], first), (2, 0, 81151))
        self.assertEqual(late.check("100", edit=True)[2], None)
        self.assertEqual(late.check("1", hold=1)[2], 81151)

    def test_invalid(self):
        for f, args in [(late.first_mark, ("2",)), (late.wait, (-1,)),
                        (late.commands, ("1", -1)), (late.strip, ("", 0))]:
            with self.assertRaises(ValueError):
                f(*args)
