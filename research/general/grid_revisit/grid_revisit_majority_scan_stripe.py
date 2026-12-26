"""Check the alternating-strip obstruction after the weighted oscillator breaks."""

from argparse import ArgumentParser

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.general.grid_revisit.grid_revisit_majority_scan import index, install
from research.general.orbits.orbits import sample


def measure(launch, count, backend):
    """The launch has successive powers of two as weights and the marker is low."""
    if not 0 < count < 128:
        raise ValueError("expected a nonzero seven-bit count")
    k = (count & -count).bit_length()-1
    preceding = 1+index(k)//2
    delay = 13 if preceding >= 4 else 6
    arrival = launch.ticks+digit.DELAY[0]+48*count+104
    origin = arrival-(launch.cut+digit.WIDTH[0])-10
    release = arrival+preceding+1
    p = origin-preceding-1
    # Two fixed lows, the moving pairs, then both emitted eastbound rays.
    probes = [(arrival-2, origin-3, 2)]
    probes += [(arrival+s, origin-s, 2) for s in range(1, preceding+2)]
    probes += [(release+s, p+s, 47) for s in range(delay+1)]
    engine, cells = sample(launch.row(count << 1), probes, backend)
    pairs = cells[1:preceding+2]
    if cells[0] != '00':
        raise ArithmeticError(("precursor", count, cells[0]))
    for i, (a, b) in enumerate(zip(pairs, pairs[1:]), 1):
        expected = '01' if a == '00' else '00'
        if (b != expected) != (i == preceding):
            raise ArithmeticError(("first break", count, i, a, b))
    windows = cells[preceding+2:]
    if preceding >= 4:
        wake = windows[0][2:4] if preceding % 2 == 0 else windows[0][3:5]
        if wake != ('11' if preceding % 2 == 0 else '00'):
            raise ArithmeticError(("wake", count, wake))
    for s, window in enumerate(windows):
        for start in (1, 2):
            strip = window[start:start+45]
            if all(a != b for a, b in zip(strip, strip[1:])):
                raise ArithmeticError(("alternating", count, s, start))
    return engine, preceding, release, p, windows[0][:5], delay


def replay(backend='auto'):
    """One common weighted board. Each assignment uses one unedited orbit."""
    launch = install((1, 2, 4, 8, 16, 32, 64), 96*127)
    return [(i, *measure(launch, i, backend)) for odd in (1, 3)
            for k in range(7) if (i := odd << k) < 128]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--backend', choices=['auto', 'avx512', 'avx2'], default='auto')
    args = parser.parse_args()
    print('count backend break release site window last_delay')
    for record in replay(args.backend):
        print(*record)
