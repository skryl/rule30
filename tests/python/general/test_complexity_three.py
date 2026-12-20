from unittest import TestCase, skipUnless
from itertools import product

from research.general.complexity import three
from research.general.complexity.sweep import DEMO, trace
from research.general.orbits.orbits import EXE


class ThreeTest(TestCase):
    def test_joint_inputs(self):
        # The four cells encode 1, a, b XOR c, a AND b AND c.
        rows = [8 + 4*a + 2*(b ^ c) + a*b*c for a, b, c in product(range(2), repeat=3)]
        self.assertEqual(three.dependencies(rows), (7, 3, 1))
        with self.assertRaises(ValueError):
            three.dependencies(rows[:-1])

    def test_rejections(self):
        for layers, data in ((DEMO, (0,)), (DEMO, (1, 0, 2)), ([DEMO[0][:2]], (0, 1, 1))):
            with self.assertRaises(ValueError):
                three.layout(layers, data)

    @skipUnless(three.PRELOAD.is_file(), "build preload_fast for accelerated setup")
    def test_against_serial(self):
        for i in range(6):
            builder = three.Segments()
            branch = three.branch
            builder.append(branch.HEAD[0], 16, "")
            branch.append_fields(builder, "0000"*i, 2*i)
            branch.append_trigger(builder)
            payload = "01100101110000101100"
            builder.append(int(payload[::-1], 2), len(payload), "")
            self.assertEqual(builder.build(), branch.build(i, payload).data)

    @skipUnless(three.PRELOAD.is_file() and EXE.is_file(), "build preload_fast and orbit_fast")
    def test_layer(self):
        for d in (0, 1):
            for data in ((0, 1, 1), (1, 0, 0)):
                layers = DEMO[:d]
                row = three.seed(layers, data)
                counts = [0, *trace(layers, data)] if d else [0]
                _, markers, result = three.sample_program(row, d)
                self.assertEqual(markers, [(i, int(i == 0)) for i in counts[:-1]])
                self.assertEqual(result, int(counts[-1] == 0))

    @skipUnless(three.PRELOAD.is_file() and EXE.is_file(), "build preload_fast and orbit_fast")
    def test_six_states_above_original_limit(self):
        first = three.MULTIPLEX[:1]
        row = three.seed(first, (1, 0, 1))
        _, markers, answer = three.sample_program(row, 1, width=6)
        self.assertEqual(markers, [(0, 1), (10, 0), (9, 0), (8, 0), (7, 0), (6, 0)])
        self.assertEqual(answer, 0)
        with self.assertRaises(ValueError):
            three.sample_program(row, 1, width=3)
