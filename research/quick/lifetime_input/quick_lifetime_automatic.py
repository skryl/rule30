"""Check the autonomous cue pairs and reproduce their prefix certificates."""
from research import REPO_ROOT
from pathlib import Path
from research.quick.lifetime.quick_lifetime import cue, next_report, step, view
from research.quick.lifetime.quick_lifetime_boxes import box, links, post, stable


def rail(length):
    c, d = 11775, 4096
    y = 0
    for _ in range(length):
        y = 2*y + (c >> 8 & 1)
        c, d = ((c >> 1) | ((c & 1) << 14)) ^ (c | d), c
    return y


def replay(a, b, high):
    n = 160
    bits = 0x7846 | ((1-a) << 8) | ((1-b) << 9) | (high << 16)
    state = rail(n) | (bits << n), n-1
    assert not cue(state)
    t, state = next_report(state)
    assert t == (1 if a else 4)
    reports = []
    for i in range(7):
        x = view(state) >> 7 & 1
        command = 1 - ((state[0] >> (state[1]+10)) & 1)
        if i == 0:
            assert (x, command) == (a, b)
        else:
            assert command == x
        reports.append((t, x, command))
        gap, state = next_report(state)
        assert gap == ((27, 12), (15, 3))[x][command]
        assert (view(state) >> 7 & 1) == 1-x*command
        t += gap
    return reports


def main():
    source = REPO_ROOT / 'Rule30/QuickLifetimeAutomaticTable.lean'
    text = source.read_text()
    R = stable()
    for a in (0, 1):
        for b in (0, 1):
            t0 = 1 if a else 4
            n = t0 + ((27, 12), (15, 3))[a][b]
            S = {0x7b46 ^ (a << 8) ^ (b << 9)}
            dest = {(x & ~64) | (a*b << 6) for x in R}
            for d in range(1 if a*b else 13):
                dest = post(dest, d)
            for t in range(n):
                assert box(S) in text
                assert all(((x & 255) in (45, 234)) == (t == t0) for x in S)
                if t == t0:
                    assert all(x >> 7 & 1 == a and x >> 9 & 1 == 1-b for x in S)
                T = post(S, t+12)
                assert links(S, dest if t+1 == n else T, t+12) in text
                S = T
            assert S <= dest
            reference = replay(a, b, 0)
            for high in (1, 0x7139, 0xf00d27abc, (1 << 200)-1):
                assert replay(a, b, high) == reference
            print(a, b, reference[:4])


if __name__ == '__main__':
    main()
