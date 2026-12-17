"""Latent one-bit selection of either exact successor on the original five rules."""
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.logic_energy.bobbin_logic_energy import erase
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import code


LEFT = tuple(tuple(map(int, s)) for s in (
    '222211110000121111212222114122111101220000111000011012',
    '222211100012222322223203322200003202201112111',
    '222211112123000222000220230000111323431202111',
    '22221111000011112111101222111100011114121012',
    '22221111000012222021112112210000111122211122221012',
))
RIGHT = tuple(tuple(map(int, s)) for s in (
    '1122221100011100012222322223004032331111201112111',
    '22221110001221222211122102201112111',
    '112222110001110001102221210012211012222112111',
    '11222211000111000122223222230000322122223023012111',
    '22221111000011112112210000111122211122221012101111',
))
PATHS = ((1, 2, 3, 3), (2, 2, 3, 4))
MARKER = (3, 4)
SLOTS = tuple('0'*i+'1'+'0'*(4-i) for i in range(5))


def steer(p, q, w):
    """A 0 becomes 3, a 1 becomes 2, then one sweep gives (q,w)."""
    out = []
    for r in w:
        out.append('0'*((r-1-p) % 5)+'1')
        p = (r-1) % 5
    return ''.join(out)+'0'*((q-p) % 5)


def key(p, q, w):
    return tuple(2 if b == '1' else 3 for b in steer(p, q, w))


def packet(a, b):
    return tuple(j for bank, data in ((LEFT, a), (RIGHT, b)) for r in data for j in bank[r])


class Setup(NamedTuple):
    driver: tuple[int, ...]
    delay: int
    program: str
    done: int

    @property
    def edit(self):
        return 5*len(self.driver)+(1 if self.delay % 2 else 2)

    def tape(self, bit):
        """The two binary words differ at exactly self.edit."""
        hold = SLOTS[1 if self.delay % 2 else 2]
        return (''.join(SLOTS[d] for d in self.driver)
                + (hold if bit else '00000')
                + ''.join(SLOTS[0] if b == '1' else hold for b in self.program)
                + '000110')

    def run(self, bit):
        """Literal binary sweep replay with no access to the controller histories."""
        u = self.tape(bit)
        t = 0
        yield t, u
        for _ in range(self.done):
            v = ''.join(SOURCE.rules[(t+i) % 5] for i, b in enumerate(u) if b == '1')
            t += len(u)
            u = v
            yield t, u


def timed(t, x, y):
    """Wake after t holding sweeps and finish at t+8."""
    if t < 0:
        raise ValueError("expected a nonnegative delay")
    a = key(3, 3, key(3, *x))
    b = key(0, 3, key(3, (y.write+4) % 5, y.ones))
    timer = code((1,)*(t+1), (0,)*t+(2,), ())
    return Setup(timer, t, steer(3, 1, packet(a, b)), t+8)


def inverse(word, exits):
    """Invert an action on one finite history without expanding a high power."""
    result = []
    for value in exits:
        p = (value-word.count(3)) % 5
        result.append(p)
        word = send(p, word).ones
    return tuple(result)


def active(n, limit):
    """Bounded search for a release of type 2 by n copies of 34."""
    if n < 0 or limit < 0:
        raise ValueError("expected nonnegative parameters")
    w = MARKER*n
    for t in range(limit+1):
        p, w = send(1, w)
        if p:
            if p == 2:
                return t, w
            raise ValueError("first nonzero exit differs from 2")
    raise ValueError("no release through the specified bound")


@lru_cache(maxsize=128)
def correction(goals):
    """Shortest simultaneous adjustment of the two three-cursor histories."""
    start = tuple(h[:3] for h in PATHS)
    paths = {start: ()}
    queue = [start]
    for x in queue:
        if x == goals:
            return paths[x]
        for r in range(5):
            y = tuple(drive(h, ((r+b) % 5,))[0] for b, h in enumerate(x))
            if y not in paths:
                queue.append(y)
                paths[y] = paths[x]+(r,)
    raise AssertionError("the two addresses should be jointly reachable")


class Frame(NamedTuple):
    p: int
    left: tuple[int, ...]
    right: tuple[int, ...]
    path: tuple[int, ...]

    @staticmethod
    def make(p, a, b):
        u = inverse(b, erase(send(p, a).ones))
        r = erase(drive(u, b)[1])
        return Frame(p, a, b, u+r)

    def fill(self, n, target):
        """Erase both flanks and leave only the requested state after n sweeps."""
        if n <= len(self.path):
            raise ValueError("insufficient cleanup time")
        path = self.path+(0,)*(n-1-len(self.path))
        h, right = drive(path, self.right)
        k, left = drive((self.p,)+h, self.left)
        assert not left and not right
        return code(k, path+(target.write,), target.ones)


def layout(v):
    """Resolve the common residual prefix before compiling either target."""
    q, a = send(3, v)
    entrances = [inverse(a, path) for path in PATHS]
    p = entrances[0][0]
    caps = [(h[0], (h[0]+2) % 5) for h in entrances]
    goals = tuple(inverse(cap, h[1:]) for h, cap in zip(entrances, caps))
    c = correction(goals)
    frames = []
    for bit, (path, h, cap) in enumerate(zip(PATHS, entrances, caps)):
        assert h[0] == (p+bit) % 5
        u, left = drive(h, a)
        r, right = drive(path, tuple((i+bit) % 5 for i in c)+cap)
        assert u == path and r[:-1] == h[1:]
        frames.append(Frame.make(r[-1], left, right))
    return q, p, c, frames


def automatic(n, x, y, limit):
    """The release driver is only (34)^n. The stored program cleans up its debris."""
    t, v = active(n, limit)
    q, p, c, frames = layout(v)
    k = max(len(f.path) for f in frames)+1
    a, b = (f.fill(k, target) for f, target in zip(frames, (x, y)))
    u = steer(q, p, packet(a, b)+c)
    return Setup(MARKER*n, t, u, t+6+k)
