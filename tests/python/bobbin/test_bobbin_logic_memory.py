from unittest import TestCase

from research.bobbin.logic_memory.bobbin_logic_memory import active, automatic, timed
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan


class MemoryTests(TestCase):
    targets = State(3, (2, 1)), State(0, (3, 0, 4))

    def check_transition(self, setup, targets):
        a, b = setup.tape(0), setup.tape(1)
        self.assertEqual(len(a), len(b))
        self.assertEqual([i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]],
                         [setup.edit])
        for bit, target in enumerate(targets):
            rows = list(setup.run(bit))
            self.assertEqual(len(rows), setup.done + 1)
            self.assertEqual(scan(*rows[-1]), target)

    def test_delayed_exact_successors(self):
        for t in (0, 1, 6):
            setup = timed(t, *self.targets)
            self.assertEqual(setup.done, t + 8)
            self.check_transition(setup, self.targets)

    def test_empty_successor(self):
        targets = State(0, ()), State(4, (1, 4))
        self.check_transition(timed(2, *targets), targets)

    def test_repeated_driver(self):
        setup = automatic(4, *self.targets, limit=2)
        self.assertEqual(setup.delay, 1)
        self.check_transition(setup, self.targets)

    def test_search_bound(self):
        with self.assertRaises(ValueError):
            active(4, 0)
        with self.assertRaises(ValueError):
            timed(-1, *self.targets)
