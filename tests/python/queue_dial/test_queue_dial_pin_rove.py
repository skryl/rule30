import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.beacon.queue_dial_beacon import Field, seed
from research.queue_dial.pin.queue_dial_pin_rove import observe, replay


class RoveTest(unittest.TestCase):
    def test_deletion(self):
        for word in words(3):
            _, t, log = replay(Program(("",)), word, len(word)+2)
            self.assertEqual(t, 8**len(word)//2)
            self.assertEqual([e.head for e in log], [*word, None])
            self.assertEqual(sum(e.bit == 0 for e in log), 1)

    def test_trigger_now(self):
        _, t, log = replay(Program(("01",)), "", 2)
        self.assertEqual((t, log[0].start, log[0].echo, log[0].bit), (0, 8, 16, 0))

    def test_change_of_side(self):
        p = Program(("01", "", ""))
        _, t, log = replay(p, "1", 5)
        self.assertEqual(t, 4)
        self.assertEqual([v.side for v in log], [0, 0, 1, 1])
        self.assertEqual([v.echo for v in log], [20, 542, 1406, 8190])
        self.assertEqual([v.spot for v in log], [13, 529, 1386, 8152])
        self.assertEqual([v.head for v in log], ["1", "0", "1", None])
        self.assertEqual(replay(p, "1", 5, "python")[1:], (t, log))

    def test_every_read_on_one_path(self):
        for p, w, n in [(Program(("0",)), "1", 4), (Program(("1",)), "1", 3),
                        (Program(("",)), "010", 4)]:
            field = Field(seed(w))
            t, log = observe(field, p, n)
            i = 0
            last = 0
            for tick, x, _ in field.readings:
                while i+1 < len(log) and log[i+1].start <= tick:
                    i += 1
                v = log[i]
                at = tick-v.start
                if tick <= t:
                    self.assertEqual(x, 0)
                    continue
                right = v.site+at-2*min(at, v.turn-v.start)
                self.assertIn(x, (right-1, right))
            for i, v in enumerate(log):
                self.assertLess(v.turn, v.echo)
                self.assertEqual(v.echo-v.start, 8*8**i)
                self.assertGreater(v.start, last)
                last = v.echo+4*8**i
                if i+1 < len(log):
                    nxt = log[i+1]
                    self.assertEqual(nxt.site-v.site, nxt.start-v.start-2*(v.turn-v.start))

    def test_repeating_queue(self):
        _, _, log = replay(Program(("1",)), "1", 4)
        self.assertEqual([v.bit for v in log], [1]*4)
        self.assertEqual([v.head for v in log], ["1"]*4)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay(Program(("",)), "0", 0)
