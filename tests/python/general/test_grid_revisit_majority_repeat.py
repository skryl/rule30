import unittest

from research.general.grid_revisit import grid_revisit_majority_repeat as line
from research.general.lamp_stop.borrow_script import Op, Sub, code


def execute(g, jobs, edit=None):
    out = [str(g)]
    for i, job in enumerate(jobs):
        g ^= i == edit
        if isinstance(job, Op):
            g = (job.k >> (g+2*job.q)) & 1
        else:
            g = int(g and "1" not in job.bits)
        out.append(str(g))
    return "".join(out)


class RepeatTests(unittest.TestCase):
    def test_reuse(self):
        jobs = [Op(6, i % 2) for i in range(12)]
        args = (1, (1,), 0, 0, 1, jobs)
        log = line.replay(*args)
        self.assertEqual(log.operands, code(jobs))
        self.assertEqual(log.registers, execute(0, jobs))
        self.assertEqual(line.replay(*args, flip_marker=True).registers, execute(1, jobs))
        for at in range(len(jobs)):
            edited = line.replay(*args, flip_stage=at)
            self.assertEqual(edited.registers, execute(0, jobs, edit=at))
            self.assertNotEqual(edited.registers[-1], log.registers[-1])

    def test_all_opcodes_and_arithmetic(self):
        jobs = [Op(k, q) for k in range(16) for q in range(2)]
        jobs += [Sub("0000"), Op(13, 1), Sub("111000"), Op(6, 1), Sub("000")]
        for k in (0, 1, 3):
            for data in (0, 1):
                for bit in (0, 1):
                    active = line.replay(k, (1,), 0, bit, data, jobs)
                    self.assertEqual((active.marker, active.digit), (1-bit, 0))
                    self.assertEqual(active.operands, code(jobs))
                    self.assertEqual(active.registers, execute(data ^ (1-bit), jobs))
                c, d = [line.replay(k, (1,), 1, b, data, jobs) for b in (0, 1)]
                self.assertEqual((c.marker, d.marker, c.digit, d.digit), (1, 0, 1, 1))
                self.assertEqual(c.control_ray, d.control_ray)

    def test_distinct_odd_counts(self):
        jobs = (Op(6, 1), Sub("00111"), Op(9, 0))
        for weight in (1, 3, 5):
            count = (weight,)
            out = [line.replay(0, count, 1, b, 1, jobs, backend="python") for b in (0, 1)]
            self.assertEqual(out[0].control_ray, out[1].control_ray)

    def test_wire_positions(self):
        jobs = (Op(8, 1), Op(14, 0))
        x = line.install(1, (1,), 0, jobs)
        zero = x.row(0)
        for k, site in enumerate(x.pins):
            other = x.row(1 << k)
            changes = [i+zero.start for i, (a, b) in
                       enumerate(zip(zero.data, other.data)) if a != b]
            self.assertEqual(changes, [site])

    def test_domain(self):
        with self.assertRaises(ValueError):
            line.install(2, (1,), 1, ())
        with self.assertRaises(ValueError):
            line.replay(0, (1,), 0, 0, 1, (), flip_stage=0)
