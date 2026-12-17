from unittest import TestCase

from research.two.renew_pipeline.two_renew_pipeline import ROUTES, Job, address, program, replay


class Pipeline(TestCase):
    def check_path(self, jobs, debit, edit=None):
        values = replay(jobs, debit, edit=edit, backend="python")
        self.assertEqual(len(values), len(jobs))
        for i, (j, v) in enumerate(zip(jobs, values)):
            self.assertEqual(v.debit, debit)
            self.assertEqual(v.operand, j.n)
            mask = (4 << j.k)-1
            underflow = debit and j.n == 0
            delta = -1 if debit else 1
            first = (j.n+delta) & mask
            if edit and edit[0] == i:
                bit = 1 << edit[1]
                if debit and j.n % bit == 0:
                    first ^= bit
                else:
                    first = (j.n ^ bit)+delta
            self.assertEqual(v.first, first)
            self.assertEqual(v.second, (first-1) & mask)
            self.assertEqual(v.underflow, underflow)
            expected = 0 if underflow else first
            self.assertEqual(v.amount, expected)
            self.assertEqual(v.zero, expected == 0)
            self.assertEqual(v.residual, max(0, expected-1))
            category = 0 if underflow else 2 if expected else 1
            debit = bool(j.policy & (1 << category))
            self.assertEqual(v.next_debit, debit)
        return values

    def test_policies(self):
        for k in range(8):
            self.assertEqual((ROUTES[k] ^ ROUTES[7-k]).bit_count(), 1)
            for n in range(3):
                self.check_path([Job(n, 1, k), Job(2, 1)], True)

    def test_all_carries(self):
        for n in range(16):
            jobs = [Job(n, 3, (n+3) % 8), Job(2, 1, 5)]
            for b in (True, False):
                self.check_path(jobs, b)
                for d in range(1, 4):
                    self.check_path(jobs, b, (0, d))

    def test_persistence(self):
        jobs = [Job(1, 5)]+[Job(i % 2, i % 3, 3+int(i % 5 < 2)) for i in range(18)]
        old = self.check_path(jobs, True)
        changed = self.check_path(jobs, True, (0, 5))
        self.assertEqual((changed[0].amount, changed[0].residual), (32, 31))
        for a, b in zip(old, changed):
            self.assertNotEqual(a.amount, b.amount)
            self.assertNotEqual(a.zero, b.zero)
            self.assertNotEqual(a.next_debit, b.next_debit)
        self.assertEqual(address(jobs, 0, 5), (471, -214))
        self.check_path(jobs, True, (12, 2))

    def test_layout(self):
        self.assertEqual(replay([], False), ())
        for k in range(5):
            job = Job(0, k)
            data = program([job])
            self.assertEqual(len(data), job.cost)
            for i in range(k+1):
                alt = program([Job(1 << i, k)])
                self.assertEqual(sum((a ^ b).bit_count() for a, b in zip(data, alt)), 1)
        for args in [(-1, 5), (8, 2), (0, -1), (1, 2, 8)]:
            with self.assertRaises(ValueError):
                Job(*args)
        with self.assertRaises(ValueError):
            replay([Job(1, 1)], True, edit=(0, 0))
