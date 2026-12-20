"""Compare the chained instruction readouts with independent arithmetic."""

from itertools import product
import unittest

from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_search import execute
from research.general.lamp_stop import borrow_chain as chain
from research.general.lamp_stop import borrow_script as scalar
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


def arithmetic(job, control):
    labels = {"clear": "000", "first": "100", "middle": "010",
              "last": "001", "both": "101"}
    enables = "111" if job.choices is None else labels[job.choices[control]]
    width = len(job.bits)
    n = int(job.bits[::-1] or "0", 2)
    data, flags = [], []
    for enable in enables:
        n -= int(enable)
        flags.append(int(n < 0))
        n %= 1 << width
        data.append(f"{n:0{width}b}"[::-1] if width else "")
    output = (flags[0], flags[1], flags[2] & (1-flags[0]))[job.mode]
    return output, tuple(data), "".join(map(str, flags))


class Mixed(unittest.TestCase):
    def test_all_settings(self):
        for a, b in product(chain.CHOICES, repeat=2):
            job = chain.Query("110", choices=(a, b))
            self.assertEqual(len(job.request()), 20)
            self.assertEqual(execute(0, job.request()), a)
            self.assertEqual(execute(1, job.request()), b)
        for c in range(2):
            self.assertEqual(execute(c, chain.ALL), "allThree")

    def test_raw_arithmetic(self):
        for w, mode in product(words(3), range(3)):
            query = chain.Query(w, mode)
            output, data, flags = arithmetic(query, 1)
            trace = chain.replay([query], backend="python")
            self.assertEqual(trace.words, (data,))
            self.assertEqual(trace.flags, (flags,))
            self.assertEqual(trace.control, f"1{output}")
            if mode == 2:
                self.assertEqual(output, int(int(w[::-1] or "0", 2) == 2))

    def test_control_through_route(self):
        for a, b in product(chain.CHOICES, repeat=2):
            jobs = [chain.Query(w, m, (a, b)) for m, w in enumerate(("00", "100", "10"))]
            for c in range(2):
                t = chain.replay(jobs, c)
                state = str(c)
                for i, q in enumerate(jobs):
                    c, data, flags = arithmetic(q, c)
                    self.assertEqual((data, flags), (t.words[i], t.flags[i]))
                    state += str(c)
                self.assertEqual(t.control, state)

    def test_all_boolean_gates(self):
        for k, q, flip in product(range(16), range(2), (None, 1)):
            jobs = [chain.Query("01"), scalar.Op(k, q), chain.parse("one=1000")]
            trace = chain.replay(jobs, flip=flip)
            result = k >> (int(flip is None)+2*q) & 1
            self.assertEqual(trace.control, f"11{result}{result}")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full stationary scans")
    def test_stationary(self):
        jobs = [chain.parse(s) for s in "two=0100 7:1 one=1000 0000 9:1".split()]
        x, pos, date = chain.install(jobs, 0, stationary=True)
        y, loc, later = chain.install(jobs, 1, stationary=True)
        self.assertEqual((pos, date), (loc, later))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                          if a != b], [pos[0][1]+1])
        self.assertEqual((pos[1], date), ((78, 3876), 25297))
        a = chain.replay(jobs, stationary=True)
        b = chain.replay(jobs, stationary=True, flip=1)
        self.assertEqual((a.control, a.matches), ("110000", ()))
        self.assertEqual((b.control, b.matches), ("111111", (date,)))
        self.assertEqual(a.words[0], b.words[0])
        self.assertNotEqual(a.words[1], b.words[1])
