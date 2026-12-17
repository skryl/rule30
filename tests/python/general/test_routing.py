import unittest
from itertools import product

from research.general.routing.routing import A7, S6, C8, TRIPLE


class TestRouting(unittest.TestCase):
    def test_guards(self):
        for processor in (TRIPLE, A7, S6, C8):
            processor.verify()

    def test_groups(self):
        for proc, expected in [(TRIPLE, 192), (A7, 2520), (S6, 720), (C8, 4)]:
            programs = proc.programs()
            self.assertEqual(len(programs), expected)
            for goal, code in programs.items():
                image = list(range(len(proc.words)))
                for c in code:
                    op = proc.commands[int(c)]
                    image = [int(op.image[i]) for i in image]
                self.assertEqual("".join(map(str, image)),goal)

    def test_raw_reads(self):
        for n,word in enumerate(TRIPLE.words):
            self.assertEqual(int(word[::3], 2), n)
        for a,b,d in product(range(2), repeat=3):
            n = 4*a+2*b+d
            first = (a,1-d,b) if a else (a,b,d^(1-b))
            second = (1-a,b,1-d)
            for command, expected in zip(TRIPLE.commands,[first,second]):
                self.assertEqual(int(command.image[n]), sum(x << (2-i) for i,x in enumerate(expected)))

    def test_cones(self):
        for proc in (TRIPLE, A7, S6, C8):
            for code in ["", "0", "1", "01", "10", "001110"]:
                prefix = proc.compile(code)
                self.assertEqual(len(prefix), sum(len(proc.commands[int(c)].prefix) for c in code))
                for s in range(len(proc.words)):
                    row = proc.seed(code,s,"11100","0101")
                    events = list(proc.replay(code,s,"11100","0101"))
                    self.assertEqual(len(events), len(code)+1)
                    t,j,w,_ = events[-1]
                    sample = list(row.cone(j,j+len(w)-1,t))[-1]
                    self.assertEqual(w,"".join(map(str,sample)))

    def test_192_programs(self):
        programs = TRIPLE.programs()
        self.assertEqual(max(map(len,programs.values())),14)
        for goal, code in programs.items():
            for state in range(8):
                events = list(TRIPLE.replay(code,state))
                self.assertEqual(events[-1][-1],int(goal[state]))
