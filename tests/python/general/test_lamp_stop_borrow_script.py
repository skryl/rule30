"""Arbitrary controllers and physical command changes on serial arithmetic."""

from itertools import product
import unittest

from research.general.lamp_stop.borrow_script import EXE, Op, Sub, code, load, replay


class Script(unittest.TestCase):
    def test_all_gates_and_edits(self):
        for k, q, g, edit in product(range(16), range(2), range(2), range(2)):
            jobs = [Op(k, q), Sub("001"), Op(6, 0)]
            row, _, _ = load(jobs, g, None)
            other, _, _ = load([Op(k, 1-q), *jobs[1:]], g, None)
            mask = jobs[0].mask()
            self.assertEqual(row[-3], q)
            self.assertEqual([i for i in range(1, -row.start+1) if row[-i] != other[-i]],
                             [i+1 for i in range(14) if mask >> i & 1])
            r = replay(jobs, g, flip_literal=0 if edit else None, backend="python")
            self.assertEqual(r.plates[0], jobs[0].plate())
            self.assertEqual(r.incoming, code([Op(k, q ^ edit), *jobs[1:]]))
            flag = k >> (g+2*(q ^ edit)) & 1
            self.assertEqual(r.states, (f"0{g}", f"0{flag}", "00", "00"))
            self.assertEqual(r.answers, ("110" if flag else "001",))

    def test_branch_changes(self):
        for word, q, control, literal in product(("000", "001"), range(2), range(2), range(2)):
            jobs = [Sub(word), Op(7, q), Sub("0000")]
            r = replay(jobs, flip_control=1 if control else None,
                       flip_literal=1 if literal else None, backend="python")
            first = int(word == "000")
            second = 1 ^ ((first ^ control) & (q ^ literal))
            self.assertEqual(r.answers, ("111" if first else "110", "1111" if second else "0000"))
            self.assertEqual(r.states, ("01", f"0{first}", f"0{second}", f"0{second}"))
            self.assertEqual(r.incoming, code([Sub(word), Op(7, q ^ literal), Sub("0000")]))

    def test_many_records(self):
        jobs = []
        flags, answers = [1], []
        for i in range(100):
            bits = f"{i % 13:05b}"[::-1]
            jobs.append(Sub(bits))
            ans = i % 13-flags[-1]
            answers.append(f"{ans % 32:05b}"[::-1])
            flags.append(int(ans < 0))
            q = (i//16) % 2
            jobs.append(Op(i % 16, q))
            flags.append((i % 16) >> (flags[-1]+2*q) & 1)
        r = replay(jobs)
        self.assertEqual(r.incoming, code(jobs))
        self.assertEqual(r.answers, tuple(answers))
        self.assertEqual(r.states, tuple(f"0{g}" for g in flags))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the delayed script")
    def test_delayed_board(self):
        jobs = [Sub("000"), Op(7, 1), Sub("00001"), Op(12, 1), Sub("00")]
        for g in range(2):
            direct = replay(jobs, g)
            delayed = replay(jobs, g, delay=0)
            self.assertEqual(delayed.contact, 55332)
            self.assertEqual(delayed.site, -2596)
            self.assertEqual(delayed.states, direct.states)
            self.assertEqual(delayed.answers, direct.answers)
            self.assertEqual(delayed.incoming, direct.incoming)
            self.assertEqual(delayed.plates, direct.plates)
