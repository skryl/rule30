import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.offset.forward_loom_offset import BLOCK, raw
from research.forward_loom.posting.forward_loom_posting import TOKENS, schedule
from research.general.sparse_tag.sparse_tag import OFFSET, PROGRAM, U


class PostingTest(unittest.TestCase):
    def test_inside_pass(self):
        for depth, m, n, b in product([1, 2], range(4), range(4), range(2)):
            w = raw(depth, m, n, b)
            post, head, age = schedule(len(w))
            self.assertEqual(head-post, 56*(m+n)+62)
            key = launch(0, w)+age
            base = post-36
            states = [s for j, s in enumerate(PROGRAM.states(w, head)) if j >= base]
            self.assertLess(launch(3*base, states[0][1]), key)
            self.assertLess(key, launch(3*(head-14), states[-15][1]))
            self.assertEqual(key == launch(3*post, states[36][1]), bool(b) and m in (n, n+1))
            if b:
                self.assertEqual(states[35][0], 7)
                self.assertEqual(states[35][1][0], "1")
                self.assertEqual(states[36], (8, states[35][1][1:]+U))
                for k in range(36, len(states)):
                    self.assertTrue(states[k][1][head-base-k:].startswith(U))
                for j, token in enumerate(BLOCK*m+"D"+BLOCK*n+"UE"):
                    k = 49+14*j+OFFSET[token]
                    self.assertEqual(states[k][1][0], "1")
                    self.assertEqual(states[k+1][1], states[k][1][1:]+TOKENS[token])

    def test_invalid(self):
        for n in [0, 28, 56, 84, 112, 224]:
            with self.assertRaises(ValueError):
                schedule(n)
