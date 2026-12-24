"""Compile a finite conditional strip after the first distant pin difference.

The compiler uses a moving prefix. The replay samples a full stationary
light cone, including every intervening tick. No interior site is edited.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from . import bobbin_logic_return_tail_prime_epoch_switch as switch
from . import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


@lru_cache(maxsize=1)
def _wind():
    return chain._boundary()


def states(payload, width, through):
    """Exact closed moving prefix including the fixed 37-site header."""
    if through < 0 or width < 1:
        raise ValueError('positive width and nonnegative time required')
    z = int(switch.row(0, payload).data, 2)
    keep = (1 << (width+switch.BASE))-1
    carry = _wind()
    for t in range(through+1):
        z &= keep
        yield z >> switch.BASE
        z ^= (z << 1) | (z << 2) | carry[t % len(carry)]


def cell(payload, t, j):
    return list(states(payload, j+1, t))[-1] >> j & 1


@dataclass(frozen=True)
class Landing:
    load: int
    pin: int
    bound: int
    ray: int
    tick: int

    def encode(self, pairs):
        """Choose literal initial bits on only the 2n higher rays.

        At the scheduled instant their values are x and y XOR x.
        The live result is never supplied to the encoder.
        """
        word = self.load % (1 << (self.ray+1))
        for i, (x, y) in enumerate(pairs):
            if (x | y) not in (0, 1):
                raise ValueError('pairs must be binary')
            for d, bit in enumerate((x, y ^ x), 1):
                j = self.ray+2*i+d
                mask = cell(word, self.tick+i, j)
                word |= (mask ^ bit) << j
        return word

    def replay(self, pairs, suffix=0, backend='auto'):
        width = self.ray + 2*len(pairs) + 1
        last = self.tick+len(pairs)
        word = self.encode(pairs) | (suffix << width)
        windows = [(t, t-switch.BASE-width+1, width) for t in range(last+1)]
        runs = []
        for c in range(2):
            payload = word | (c << self.pin)
            engine, out = sample(switch.row(0, payload), windows, backend)
            observed = [int(z, 2) for z in out]
            if observed != list(states(payload, width, last)):
                raise AssertionError('moving-prefix and physical replay disagree')
            runs.append(observed)
        return engine, runs


def find(load, pin, bound, limit):
    """Find the furthest initial wavefront at the first crossing of bound."""
    if not 7 <= pin < bound or load < 0 or load >> pin & 1:
        raise ValueError('choose a clear pin beyond the controller and a larger bound')
    width = bound+2
    runs = (states(load | (c << pin), width, limit) for c in range(2))
    for t, (a, b) in enumerate(zip(*runs)):
        j = (a ^ b).bit_length()-1
        if j >= bound:
            return Landing(load, pin, bound, j, t)
    raise ValueError('no crossing in the requested finite window')


def history(runs, pin, ray, t):
    """Recover one causal path by tracing back actual differing writes."""
    diff = [a ^ b for a, b in zip(*runs)]
    path = []
    while True:
        if not (diff[t] >> ray & 1):
            raise ValueError('no live difference at this event')
        while t and diff[t-1] >> ray & 1:
            t -= 1
        path.append((ray, t))
        if t == 0:
            if ray != pin:
                raise ValueError('the history did not reach the unique pin')
            return path[::-1]
        t -= 1
        for j in (ray-1, ray-2):
            if diff[t] >> j & 1 and all(
                (v[t+1] >> ray ^ v[t] >> ray ^ v[t] >> j) & 1 == 0 for v in runs
            ):
                ray = j
                break
        else:
            raise ValueError('no predecessor supplies the toggled target')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=128)
    parser.add_argument('--limit', type=int, default=2048)
    parser.add_argument('--count', type=int, default=16)
    args = parser.parse_args()
    landing = find(19 | (0x9D17 << 7) & ~(1 << 13), 13, args.bound, args.limit)
    pairs = [(0, (i*i+i//2) % 2) for i in range(args.count)]
    engine, runs = landing.replay(pairs)
    path = history(runs, landing.pin, landing.ray+2*args.count, landing.tick+args.count)
    print(landing)
    print('backend', engine, 'causal writes', len(path)-1, 'last event', path[-1])
