from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_calls import (
    ACTOR, ARRAY, PULSES, SIGNALS, Machine, equal, execute, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class CallTests(TestCase):
    def test_packets(self):
        for modes, table in ((SIGNALS, ACTOR), (PULSES, ARRAY)):
            for i, s in enumerate(modes):
                phase = tuple(map(int, s))
                for j, bank in enumerate(table):
                    for digit, raw in enumerate(bank):
                        self.assertEqual(drive(phase, tuple(map(int, raw))),
                                         (phase, (digit,) if i == j else ()))

    def test_equal(self):
        for xs, ys in (('', ''), ('', '0'), ('0', ''), ('10', '10'),
                       ('01', '011'), ('011', '010'), ('011', '011')):
            r = equal(xs, ys)
            self.assertEqual(r.result, 'equal' if xs == ys else 'different')
            if xs == ys:
                self.assertEqual(r.sweeps, 18*len(xs)+10)

    def test_reread(self):
        # Distinct per-gap control digits make all positions observable.
        for address in range(3):
            m = Machine()
            a, b = ('1', '4', '3', '0'), ('3', '1', '4', '0')
            controls = m.lookup(address, tuple(map(m.text, a)), tuple(map(m.text, b)))
            for xs in ('011', '100'):
                raw, node = m.install_node(m.row(controls, xs))
                _, t, _, raw, node = execute(raw, node, 12)
                selected = (a, b)[int(xs[address])]
                cells = ''.join(selected[i]+'2'*int(d) for i, d in enumerate(xs))+selected[-1]
                self.assertEqual(read(raw, node, t), State(0, tuple(map(int, cells))))

    def test_single_step(self):
        # The same controller serves both bit choices for each width.
        for n in range(3):
            m = Machine()
            suffixes = ('0', '11')
            branches = (('3',)*(n+2), ('4',)*(n+3))
            controls = m.shift(n, suffixes, tuple(tuple(map(m.text, q)) for q in branches))
            for b in (0, 1):
                xs = '01'[:n]
                raw, node = m.install_node(m.row(controls, str(b)+xs))
                _, t, _, raw, node = execute(raw, node, 12)
                marker = str(b+3)
                cells = marker+''.join('2'*int(d)+marker for d in xs+suffixes[b])
                self.assertEqual(read(raw, node, t), State(0, tuple(map(int, cells))))

    def test_cyclic_program(self):
        p = ('01', '', '0')
        self.assertEqual(replay(p, '10', 3)[:4],
                         (19985629244820, 61068096884041, 36, 'pending'))
        self.assertEqual(replay(p, '10', 7)[:4],
                         (39417948229697464740128299720, 120445489642908828146137732631,
                          84, 'drains'))

    def test_boundaries(self):
        self.assertEqual(replay(['1'], '', 3).result, 'drains')
        self.assertEqual(replay(['1'], '0', 0).result, 'pending')
        self.assertEqual(replay(['1'], '0', 3).result, 'drains')
        for p, w, k in (([], '', 0), (['1'], '', -1), (['3'], '', 1), (['1'], '2', 1)):
            with self.assertRaises(ValueError):
                replay(p, w, k)
