import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source
from research.watch_head.split.watch_head_split import State, decode, header, period, replay, seed


class Split(unittest.TestCase):
    def test_all_small_inputs(self):
        for s in range(1, 8):
            for a, d in itertools.product(range(s+1), (0, 1)):
                st = State(a, s-a, d)
                _, log = replay(st, 2*(s+1), precision=2)
                self.assertEqual(log[-1].tick, period(s.bit_length())*(2 << s.bit_length()))
                self.assertEqual((log[-1].x, log[-1].y, log[-1].back, log[-1].laps),
                                 (st.x, st.y, d, 1))
                for e in log:
                    self.assertEqual((e.x, e.y, e.back, e.laps), (st.x, st.y, st.back, st.laps))
                    st = st.step()

    def test_odd_clock(self):
        for k in (1, 2, 3, 4):
            s = (1 << k)-1
            fast = Source(header(k, s), 1 << k)
            slow = Source(header(k, s), period(k))
            self.assertEqual(slow.distances(k+2), fast.distances(k+2))

    def test_ordinary_and_mirrored(self):
        for st in (State(3, 2), State(1, 3, 1), State(1, 0), State(0, 1, 1)):
            _, normal = replay(st, 24)
            for r in (0, 1, 2):
                _, other = replay(st, 24, flip=r)
                reversal = st.sending+r*(st.total+1)
                self.assertEqual(other[:reversal+1], normal[:reversal+1])
                for e, f in zip(normal[reversal+1:], other[reversal+1:]):
                    self.assertEqual((e.x, e.y, e.back), (f.y, f.x, 1-f.back))
                    if e.old is not None:
                        self.assertEqual((e.old, e.written), (f.written, f.old))
                        self.assertNotEqual(e.target[0] == e.target[-1], f.target[0] == f.target[-1])

    def test_seed_and_whole_row(self):
        for s in range(1, 4):
            k = s.bit_length()
            for a, back in itertools.product(range(s+1), (0, 1)):
                st = State(a, s-a, back, 2)
                x = seed(st)
                self.assertEqual(x.start, -2*period(k)*(st.index(k)+1))
                self.assertEqual(x.data[0], "1")
                self.assertEqual(x.data[-x.start:], header(k, s))
                y = seed(st.step(), backend="python")
                t = period(k)*(1 if st.sending else (1 << k)-s)
                _, (bits,) = sample(x, [(t, t+y.start, len(y.data))])
                self.assertEqual(y.data, bits)
                self.assertEqual(y.start, x.start-2*t)

    def test_python(self):
        st = State(3, 2, 1, 4)
        _, log = replay(st, 9, precision=2, backend="python")
        self.assertEqual(log[0].laps, 0)
        self.assertEqual(log[-1].laps, 1)
        _, slow = replay(State(1, 1), 6, width=3, backend="python", flip=1)
        self.assertEqual(slow[-1].tick, 16*136)

    @unittest.skipUnless(EXE.is_file(), "large replay needs make orbit_fast")
    def test_five_bits(self):
        _, log = replay(State(19, 10), 60, precision=2)
        self.assertEqual(log[-1].tick, 133120)
        self.assertEqual((log[-1].x, log[-1].y, log[-1].laps), (19, 10, 1))

    def test_variable_gap(self):
        # Either direction selects a known strip above an arbitrary target.
        for s in range(1, 8):
            k = s.bit_length()
            head = header(k, s)
            d, f = Source(head, 1 << k).distances(k+2)[-2:]
            t = period(k) << k
            width = f+k+2
            _, (first, alternate) = sample(Row(head), [(0, -f, width), (t, t-f, width)])
            bias = int(alternate[0])
            for q, y in itertools.product((0, 1), repeat=2):
                upper = (first, alternate)[q][1:]
                x = Row(str(y)+upper, -f, "011")
                self.assertEqual(x[-d], q)
                _, (a, b) = sample(x, [(t, t-f, width), (2*t, 2*t-f, width)])
                self.assertEqual(a, str(y ^ q ^ bias)+(alternate, first)[q][1:])
                self.assertEqual(b, str(1-y)+upper)

    def test_example_table(self):
        # Bits Z, Y and direction Q occupy rays -15, -14 and -13.
        for q, y, z in itertools.product((0, 1), repeat=3):
            x = Row(f"{z}{y}{q}"+"0"*12+"11011", -15, "101100")
            checks = [(1, 1-14, 1), (7, 7-14, 2), (1088, 1088-14, 2),
                      (2176, 2176-15, 3), (2177, 2177-15, 1)]
            _, (first, write, middle, last, out) = sample(x, checks)
            self.assertEqual(first, str(y ^ q))
            self.assertEqual(write[1], str(1-q))
            self.assertEqual(middle, f"{y ^ (1-q)}{1-q}")
            self.assertEqual(last[1:], f"{1-y}{q}")
            if not q:
                self.assertEqual(write[0], middle[0])
                self.assertEqual(int(out), int(last[0]) ^ int(write[0]))
                _, changed = sample(x, checks, flip=(7, 7-14))
                self.assertEqual(changed[3][1:], f"{y}0")
                self.assertEqual(int(changed[4]), int(changed[3][0]) ^ y)

    def test_example_direction_change(self):
        for q, y in itertools.product((0, 1), repeat=2):
            x = Row(f"01{y}{q}"+"0"*12+"11011", -16)
            _, (a, b) = sample(x, [(1088, 1088-14, 2), (2176, 2176-14, 2)],
                               flip=(7, 7-13))
            self.assertEqual(a[1], str(q))
            self.assertEqual(b, f"{int(a[0]) ^ (1-q)}{1-q}")

    def test_errors(self):
        for args in ((0, 0), (-1, 2), (1, 1, 2), (1, 2, 1, -1)):
            with self.assertRaises(ValueError):
                State(*args)
        with self.assertRaises(ValueError):
            seed(State(2, 2), width=2)
        for kw in ({"commands": 0}, {"commands": 2, "flip": 0},
                   {"commands": 2, "precision": 0}):
            with self.assertRaises(ValueError):
                replay(State(2, 1), **kw)
        with self.assertRaises(ValueError):
            decode("0000", 2, 1)
