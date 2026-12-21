from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_cycler_twin_stream as stream
from research.bobbin.logic_return.bobbin_logic_return_cycler_relay import block
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send


class TestStream(TestCase):
    def test_local_read(self):
        for b, p in enumerate(stream.PHASES):
            dest = p[1:]+'0'
            self.assertEqual(block(p, stream.FIRST[b]), ('44444', ''))
            self.assertEqual(block('44444', stream.LAST[b]), (dest, ''))
            self.assertEqual(block(p, stream.FRONT[b]), (stream.INNER, ''))
            self.assertEqual(block(stream.INNER, stream.REAR[b]), (dest, ''))
            for j in range(2):
                word = stream.CHANGE[b][j]
                expected = ''.join(map(str, stream.bank(word)))
                self.assertEqual(block(p, str(j+1)), (p, expected))
        for d, image in enumerate(stream.IMAGE):
            self.assertEqual(block(stream.INNER, image), (stream.INNER, str(d)))
        for d in '12':
            self.assertEqual(block(stream.COLLAPSE, d), (stream.COLLAPSE, '3'))

    def test_pop(self):
        for t in product('01', repeat=4):
            word = ''.join(t)
            end = '401'
            for first in (False, True):
                bank = '01' if first else ''
                u = ''.join(map(str, stream.bank(bank)))+stream.stack(word, end)
                p, out = block(stream.PHASES[int(t[0])], u)
                self.assertEqual(p, stream.PHASES[int(t[0])][1:]+'0')
                v = stream.update(bank, word[0])
                self.assertEqual(out, ''.join(map(str, stream.bank(v)))+stream.stack(word[1:], end))

    def test_limits(self):
        seen = set()
        for n in range(9):
            for t in product('01', repeat=n):
                word = ''.join(t)
                pair = stream.counts('01', word)
                bank = stream.update('01', word)
                self.assertEqual(pair, (bank.count('0'), bank.count('1')))
                self.assertNotIn(pair, seen)
                seen.add(pair)
            self.assertGreaterEqual(sum(stream.counts('01', '01'*n)), 2**n)

    def test_independent_fields(self):
        words = [''.join(t) for t in product('01', repeat=3)]
        end = (1, 3)
        inputs = [stream.install('01', w, end) for w in words]
        self.assertEqual(len(set(map(len, inputs))), 1)
        functions = set(zip(*words)) | {tuple('0'*8), tuple('1'*8)}
        functions |= {tuple('1' if d == '0' else '0' for d in v) for v in functions}
        self.assertLessEqual(set(zip(*inputs)), functions)
        for w, bits in zip(words, inputs):
            state = scan(0, bits)
            for _ in range(5*len(w)):
                state = send(*state)
            self.assertEqual(state, State(0, stream.bank(stream.update('01', w))+end))

    def test_all_programs(self):
        self.assertEqual(len(stream.ANSWERS), 32)
        for key, program in stream.ANSWERS.items():
            self.assertLessEqual(len(program), 5)
            for i, expected in enumerate(key):
                state = State(i, stream.digits(program))
                for _ in range(8):
                    state = send(*state)
                if expected == '1':
                    self.assertFalse(state.ones)
                else:
                    self.assertTrue(stream.permanent(*state))

    def test_binary(self):
        high = stream.replay('01', '0011', '10000')
        low = stream.replay('01', '0101', '10000')
        self.assertEqual(high, stream.Replay(806590, 4, (3, 7), 0, 92, 41171608, True))
        self.assertEqual(low, stream.Replay(806590, 4, (5, 8), 3, 92, 41180339, False))
