"""First-contact Bobbin write from two independently encoded times."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import release
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import pack

FLAG = '0000000010000'


class Result(NamedTuple):
    width: int
    contact: int
    date: int
    end: int | None


def seed(i, j):
    return pack(release(i, 4) + release(j, 4) + '0')


def edited(r):
    if not 0 <= r < len(FLAG):
        raise ValueError('index outside the generated word')
    return FLAG[:r]+('0' if FLAG[r] == '1' else '1')+FLAG[r+1:]


def finish(w):
    for t, v, s in literal(w, 5):
        if not v:
            return t
        if s.write == 4 and s.ones and 3 not in s.ones:
            return None
    raise AssertionError('no terminal certificate')


def replay(i, j):
    w = seed(i, j)
    if len(w) > 30*(35*i**3+35*j**3+9)+21:
        raise AssertionError('unexpected input size')
    contact = date = None
    for n, (t, u, s) in enumerate(literal(w, 2*min(i, j)+5), -2):
        if n == 2*min(i, j):
            contact = t
            if s.write or s.ones[-1] != 0:
                raise AssertionError('missing low target')
        elif n == 2*min(i, j)+1:
            date = t
            expected = 3 if i == j else 4
            if s.write != expected or s.ones[-1] != expected:
                raise AssertionError('wrong target write')
            if (u == FLAG) != (i == j) or t % 5:
                raise AssertionError('wrong arrival')
        elif n == 2*min(i, j)+2 and i != j:
            if s.write != 4 or 3 in s.ones or not s.ones:
                raise AssertionError('missing permanent control')
    if i == j and (u or t != date+14):
        raise AssertionError('wrong empty command')
    return Result(len(w), contact, date, t if not u else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('i', type=int)
    parser.add_argument('j', type=int)
    args = parser.parse_args()
    r = replay(args.i, args.j)
    print(f'input bits={r.width} first contact={r.contact} next tape at={r.date}')
    if r.end is None:
        print('target writes 4, permanent survival')
    else:
        print(f'target writes 3, tape={FLAG} first empty={r.end}')
        print('edits preserving exhaustion:', [i for i in range(13) if finish(edited(i)) is not None])


if __name__ == '__main__':
    main()
