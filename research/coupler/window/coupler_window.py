"""The marker 111??0 on a stationary Canal receiver."""
from research.coupler.overview.coupler import successors
from research.coupler.wake.coupler_wake import seed
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import CLOCK


def gate(p, word):
    """Inputs at sites 1 through 8, packed low site first."""
    a, b, c, d, e, f, g, h = (bool(word >> i & 1) for i in range(8))
    return (
        (not d and e) or (not f and (not d or not e)),
        d != e,
        not d and (e or f),
        (c and (d or e)) or (not d and e),
        not d or (not e and not f and (g or h)),
        c or (e and (f or g)),
        b or (not e and not f),
        not c or e,
        b or not d,
        not c,
        b,
        a,
        not e and (f or not g),
    )[p]


def quiet_prefixes():
    """Five-bit prefixes surviving sixteen ticks, with fresh eastern bits."""
    sets = [set(range(32)) for _ in range(13)]
    for _ in range(16):
        new = []
        for p, states in enumerate(sets):
            waiting = {x for x in states if (CLOCK >> p & 1) or not x & 1}
            new.append(successors(waiting, 5, p))
        sets = new[-1:]+new[:-1]
    return sets


def check():
    """Replay enough eastern bits for the entire remaining cone."""
    cases = 0
    for p, allowed in enumerate(quiet_prefixes()):
        duration = (24-p) % 13
        for word in range(1 << max(8, duration+1)):
            if word % 32 not in allowed:
                continue
            cases += 1
            state, due = word, gate(p, word)
            for u in range(duration+1):
                c = CLOCK >> ((p+u) % 13) & 1
                if not c and state & 1:
                    if u != duration or (4 <= p <= 11 and not due):
                        raise AssertionError((p, word, u))
                    break
                state = (2*state+c) ^ (state | state >> 1)
            else:
                if due:
                    raise AssertionError((p, word, "missing"))
    return cases


def replay(row, end, backend="auto"):
    mode, out = sample(row, [(t, -2, 6) for t in range(end+1)], backend)
    marker = next((t for t, w in enumerate(out) if w[:3] == "111" and w[5] == "0"), None)
    hit = next((t for t, w in enumerate(out) if w[2:4] == "01"), None)
    return mode, marker, hit


if __name__ == "__main__":
    print("cones", check())
    for n in (0x1316, 0xF316, 0x1216, 0xF216, 0xE496):
        print(hex(n), *replay(seed(n), 130))
