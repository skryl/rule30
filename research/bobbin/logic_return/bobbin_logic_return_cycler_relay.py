"""One stored hold/increment word regenerates on every six-sweep pass.

The finite timing program and Boolean table are shared by every input.
The replay advances only the five binary appendants. Register checkpoints
are assertions on its output and never feed back into the simulation.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan
from .bobbin_logic_return import SLOTS, sweep as binary_sweep
from .bobbin_logic_return_cut_sensor import TAPS, packet, tag
from .bobbin_logic_return_fold import spell, sweep

LEFT = '2114040234024330412112112112112100012412412412230123123404022440231343223340013010112111313413134134131124343404411343223301013041113413232122112123301'
RIGHT = '233430101330121123113224330304021212322123221232234301231343343132332334113132324304001212023432344033011223344034042424344243443422424434401121330100113440402323434043402340'
IDLE = '34341341342'
COMMON = (1, 3, 4, 23, 32, 36, 50, 53, 55, 58, 65)
ACTIVE = '002030'
READ = '002033'
OUT = '412332'
FINAL = '412330'
ZERO_TEST = '1000010000'


def data(bit, n):
    return LEFT+'0'*n+RIGHT if bit else '0'*n+IDLE


def block(phases, word):
    """Check a pulse in the high-position representation."""
    out = ''
    for p in map(int, phases):
        q, word = sweep(p, word)
        out += str(q)
    return out, word


def address(bit, n):
    phases, w = block(READ, data(bit, n))
    if phases != FINAL:
        raise AssertionError('release changed exit history')
    a, w = sweep(4, w)
    q, w = sweep(a, w)
    z, _ = sweep(q, w)
    return a, q, z


@lru_cache(maxsize=16)
def stage(flags):
    """Flags are in order n mod 5, then 5 + n mod 5 for increment."""
    if len(flags) != 10 or set(flags)-set('01'):
        raise ValueError('expected ten flags, idle then increment')
    pieces = []
    for a in range(5):
        r = (a-4) % 5
        _, hi, _ = address(True, r)
        row = []
        for q in range(5):
            bit = q == hi
            _, _, base = address(bit, r)
            row.append((4*int(flags[5*bit+r])-tag(a, q)-base) % 5)
        k = 2*sum(row) % 5
        charges = [(v+2*(q < k)) % 5 for q, v in enumerate(row)]
        pieces.extend(packet(a, j)*(sum(charges[:j+1]) % 5) for j in range(4))
    return ''.join(pieces)+spell(0, TAPS)


def digits(word):
    return tuple(map(int, word))


@lru_cache(maxsize=16)
def clock(k, flags):
    if k < 0:
        raise ValueError('expected a nonnegative pass count')
    driver = convert(digits(OUT*k+FINAL), digits('020300'*k+'020334'), digits(stage(flags)))
    return ''.join(SLOTS[d] for d in driver)


def tape(bit, xs, k, flags=ZERO_TEST):
    """The operation bit only enables otherwise blank slots."""
    if bit not in (0, 1) or set(xs)-set('01'):
        raise ValueError('expected a mode bit and binary register slots')
    left = ''.join(SLOTS[int(d)] if bit else '00000' for d in LEFT)
    reg = ''.join(d+'0000' for d in xs)
    right = ''.join(SLOTS[int(d)] if bit or j in COMMON else '00000'
                    for j, d in enumerate(RIGHT))
    return left+reg+right+clock(k, flags)


def replay(bit, xs, k, flags=ZERO_TEST):
    word = tape(bit, xs, k, flags)
    commands = 0
    yield 0, commands, word
    for i in range(1, 6*k+11):
        commands, word = binary_sweep(commands, word)
        yield i, commands, word


def verify(bit, xs, k, flags=ZERO_TEST):
    n = xs.count('1')
    for i, cmd, word in replay(bit, xs, k, flags):
        if i <= 6*k and i % 6 == 0:
            phase, highs = scan(cmd, word)
            exp = digits(data(bit, n+bit*(i//6)))
            if (phase, highs[:len(exp)]) != State(0, exp):
                raise AssertionError('register checkpoint')
    if word[-3] != flags[5*bit+(n+bit*k) % 5]:
        raise AssertionError('wrong result bit')
    return cmd, word[-3]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('xs', help='binary input slots')
    parser.add_argument('k', type=int, help='passes before readout')
    parser.add_argument('--flags', default=ZERO_TEST, help='ten bits in hold then increment order')
    a = parser.parse_args()
    print('initial bits', len(tape(a.bit, a.xs, a.k, a.flags)))
    cmd, result = verify(a.bit, a.xs, a.k, a.flags)
    print('sweeps', 6*a.k+10, 'commands', cmd, 'answer', result)


if __name__ == '__main__':
    main()
