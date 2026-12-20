"""Independent checks of wrapped controller support after a stack pop."""

from itertools import product
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory
import unittest

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_base25_switch import X
from research.bobbin.logic_return.bobbin_logic_return_pressure_short import ACTIVE, FINISH
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


PATHS = {
    'base25': [s[:-1]+'_'+s[-1] for s in X[:2]],
    '230022': [ACTIVE[0]+'_'+FINISH[0], ACTIVE[1][:-4]+'_'+FINISH[1]],
}


def relative(word):
    return tuple((d-word[0]) % 5 for d in word)


def direct(name, mass, limit):
    """Use the source transducer and literal sets of successor profiles."""
    branches = {}
    for n in range(1, mass+1):
        for w in product(range(5), repeat=n):
            arms = []
            for path in PATHS[name]:
                start, end = path.split('_')
                first, *rest = map(int, start)
                u = drive(rest, tuple((first+d) % 5 for d in w))[1]
                child = set()
                if u:
                    checkpoint = u
                    for k in range(limit):
                        z = drive(map(int, end+'0'), u)[1]
                        if len(z) > mass:
                            child.add(None)
                        for i in range(len(z)):
                            for j in range(i+1, min(i+mass, len(z))+1):
                                child.add(relative(z[i:j]))
                        u = drive((0, 0), u)[1]
                        if u == checkpoint:
                            break
                        if k & (k+1) == 0:
                            checkpoint = u
                    else:
                        child.add(None)
                if not child:
                    break
                arms.append(child)
            if len(arms) == 2:
                branches[w] = arms

    def support(mode):
        live = set(branches)
        while live:
            allowed = set(map(relative, live))
            if mode == 'escape':
                allowed.add(None)
            new = {w for w in live if all(arm & (allowed if mode != 'copy' else {relative(w)})
                                          for arm in branches[w])}
            if new == live:
                break
            live = new
        return {''.join(map(str, w)) for w in live}

    return {mode: support(mode) for mode in ('closed', 'copy', 'escape')}


@unittest.skipUnless(which('g++'), 'requires a C++17 compiler')
class Renew(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.binary = str(Path(temp.name) / 'renew')
        src = REPO_ROOT / 'research' / 'bobbin' / 'logic_return' / 'tail_renew.cpp'
        subprocess.run(['g++', '-O3', '-std=c++17', str(src), '-o', cls.binary], check=True)

        cls.neutral = str(Path(temp.name) / 'neutral')
        src = src.with_name('tail_neutral.cpp')
        subprocess.run(['g++', '-O3', '-std=c++17', str(src), '-o', cls.neutral], check=True)

    def test_profiles(self):
        for name in PATHS:
            for mode, words in direct(name, 6, 2).items():
                with self.subTest(name=name, mode=mode):
                    out = subprocess.check_output([self.binary, name, '6', '2', mode, '--list'],
                                                  text=True).splitlines()
                    self.assertEqual(out[0], 'visited 19530')
                    self.assertEqual(int(out[1].split()[-1]), len(words))
                    self.assertEqual(set(out[3:]), words)

    def test_support(self):
        probes = [('base25', '106317 3638 17 0'), ('230022', '417996 24711 280 17 0')]
        for name, trace in probes:
            lines = subprocess.check_output([self.binary, name, '9', '64', 'closed'],
                                            text=True).splitlines()
            self.assertEqual(lines, ['visited 2441405', 'remaining '+trace])


    def test_neutral(self):
        for name, unit, depth in [('base25', '2', 5), ('230022', '2', 7), ('230022', '14', 4)]:
            paths = [tuple(map(int, p[:depth])) for p in PATHS[name]]
            expected = {}
            for n in range(5):
                for w in product(range(5), repeat=n):
                    mask = 0
                    for r in range(5):
                        for x in paths:
                            high = tuple((d+x[0]) % 5 for d in w)
                            history = ((x[0]+r) % 5,) + drive(x[1:], high)[0]
                            if drive(history, tuple(map(int, unit)))[0] != history:
                                break
                        else:
                            mask |= 1 << r
                    if mask:
                        expected[''.join(map(str, w)) or '-'] = mask
            out = subprocess.check_output([self.neutral, name, '4', unit, str(depth), '--list'],
                                          text=True).splitlines()
            self.assertEqual(out[-3], 'visited 781')
            self.assertEqual(out[-1], f'passed {len(expected)}')
            self.assertEqual({w: int(r) for w, r in (line.split() for line in out[:-3])}, expected)

    def test_full_guard(self):
        for name, count in [('base25', 213555), ('230022', 782656)]:
            out = subprocess.check_output([self.neutral, name, '11'], text=True).splitlines()
            self.assertEqual(out, ['visited 61035156', f'early {count}', 'passed 0'])

    def test_bounds(self):
        for args in ['unknown 7 2 copy', '230022 0 1 copy', '230022 13 1 copy',
                     'base25 9 0 escape', 'base25 4 1 unknown']:
            status = subprocess.run([self.binary, *args.split()], capture_output=True)
            self.assertEqual(status.returncode, 2)
