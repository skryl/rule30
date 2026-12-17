"""A natural two-contact veto at site S+6 of a Canal clock."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM, _pair
from research.canal.ballot_release.canal_ballot_release import initial as release_input
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE, tick
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT

PATCH = (2, 3, 5, 8, 12)
DATES = (*range(11), 51, 90, 125, 176, 180, 193, 206, 219, 226, 232)
WIRES = ((47, 55, -51), (-48, 54, 51), (49, -54, 51), (-50, 54, 51),
         (51, -53, -50), (50, 54, 51), (-52, 54, -51), (50, -55, -51),
         (-51, 53, -50), (51, -54, 49), (-49, -53, -51))


def encode(bits, distance=1, east=None):
    """B=533m and S=B−41. The only data cells are B+6 and B+14."""
    a, v = _pair(bits)
    if distance < 1:
        raise ValueError("choose a positive distance index")
    patch = list(RIGHT)
    for i in PATCH:
        patch[i-1] = str(1-int(patch[i-1]))
    patch[5], patch[13] = str(a), str(v)
    if east is None:
        return Row("".join(patch), 533*distance+1, LEFT, RIGHT)
    return Row("".join(patch[:320]), 533*distance+1, LEFT, east)


def initial(bits):
    a, v = _pair(bits)
    return release_input(f"{1-a}1{v}")


def word(a, v):
    return (0x7E6 if a else 0x546) | ((1-v) << 12)


def verify():
    """Check all 13-bit contact rows with each of the sixteen four-bit extensions."""
    safe = SAFE
    for t in range(7):
        safe = {tick(z | (b << 11), (CLOCK >> t) & 1) % 2048
                for z in safe for b in (0, 1)}
    for a in (0, 1):
        for v in (0, 1):
            for extension in range(16):
                z = word(a, v) | (extension << 13)
                assert z >> 5 & 1 == a and z >> 12 & 1 == 1-v
                for t in range(9):
                    c = (CLOCK >> (1+t)) & 1
                    assert c or not z & 1
                    assert (z >> 5 & 1) == ((0xCB if a else 0xFE) >> t & 1)
                    if t == 3:
                        assert (z >> 4 & 1, z >> 9 & 1, z >> 5 & 1) == (a, a*v, 1)
                    if t == 6 and not (a and not v):
                        assert z % 2048 in safe
                    z = tick(z, c)
                assert (z >> 4 & 1, z >> 5 & 1) == (1, a*(1-v))


def _read(k, row):
    def g(i):
        return int(row[abs(i)-1]) ^ (i < 0)

    def slot(i, j):
        return str(g(j)) if g(i) else ""

    def bits(*xs):
        return "".join(str(g(i)) for i in xs)

    if k < 11:
        a, v, z = map(g, WIRES[k])
        raw = (a, z, z, 1-z, v, a, 1-z, z, z, 1-v, 1-a)
        tail = ((0, a, z), (3, 1, z), (4, v, 1-z), (5, a, z),
                (5, a, 1-z), (6, 1, z), (9, 1-v, z))
        return ("".join(map(str, raw[k:]))
                + "".join(str(y) for i, present, y in tail if i < k and present))
    if k == 11:
        return slot(-30, 6)+bits(6, 45, -50, 50)+slot(-30, 6)
    if k == 12:
        return slot(25, 6)+bits(-49, -41, 41)+slot(25, 6)
    if k == 13:
        return slot(-16, -31)+bits(31, -31)+slot(-28, -6)
    if k == 14:
        return slot(32, 6)+slot(-6, -6)+slot(-7, 6)+bits(-31)
    if k == 15:
        return slot(31, -5)+bits(-32, -6)+slot(6, 6)
    if k == 16:
        return slot(-16, -5)+bits(23)+slot(6, -23)
    if k == 17:
        return bits(25)+slot(6, 21)
    if k == 18:
        return slot(-6, -5)+2*slot(30, -5)+bits(5)
    if k == 19:
        return bits(-5)+slot(10, 6)
    if k == 20:
        return slot(-6, 5)
    # S-1 and S at the steady clock.
    return slot(-2, 2)+row[0]


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    flips: tuple[tuple[int, int], ...]
    prior: str
    samples: str
    contact: int
    generated: tuple[int, int]
    launch: int | None
    alarm: int | None


def replay(bits, distance=1, change=False, cut=None, rounds=6, backend="auto", east=None):
    """Optional diagnostics either change the second contact or erase a held high."""
    a, v = _pair(bits)
    if rounds < 1:
        raise ValueError("choose a positive number of rounds")
    if cut is not None and (change or bits != "10" or cut not in range(10)):
        raise ValueError("erase one of the ten held samples on the original 10 run")
    field = encode(bits, distance, east)
    s = 533*distance-41
    flips = ((223, s+13),) if change else ()
    if cut is not None:
        flips = ((180+13*cut, s+6),)
    requests = [(t, s+1, 55) for t in DATES]
    for n in range(rounds):
        requests.extend((t+13*n, s-1, 2) for t in (233, 234, 244))
    horizon = max(1677*distance+670, requests[-1][0]+200)
    monitor = [(i, -3, 1) for i in range(horizon+1)]
    inlet = [(i, s, 17) for i in range(381)]
    marked = [(i, s+6, 1) for i in range(180, horizon+1, 13)]
    windows = sorted(requests+monitor+inlet+marked)
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))
    # Reconstruct the edited cell only on the row where the change occurs.
    for t, j in flips:
        for w in windows:
            if w[0] == t and w[1] <= j < w[1]+w[2]:
                i = j-w[1]
                data[w] = data[w][:i]+str(1-int(data[w][i]))+data[w][i+1:]
    prior = "".join(data[w][6] for w in inlet[:232])
    samples = "".join(data[w] for w in marked)
    contact = int(data[inlet[223]][1:14][::-1], 2)
    generated = tuple(int(data[inlet[226]][i]) for i in (5, 10))
    launch = next((i for i, w in enumerate(inlet) if data[w][:2] == "01"), None)
    first = "".join(data[w] for w in monitor).find("1001")
    alarm = None if first < 0 else first+3
    commands = []
    if cut is None:
        effective = v ^ change
        send = a*(1-effective)
        assert contact == word(a, effective)
        assert generated == (a, a*effective)
        assert samples[:4] == str(a)*4 and samples[4] == str(send)
        if not send:
            assert "1" not in samples[4:]
        for k, window in enumerate(requests):
            tape = _read(k, data[window])
            commands.append((window[0], tape))
            if not tape:
                break
        reference = initial(bits)
        alternate = initial(f"{a}{effective}")
        n = len(requests)-1
        start = [w for _, w in PROGRAM.states(reference, n)]
        end = [w for _, w in PROGRAM.states(alternate, n)]
        assert [w for _, w in commands] == start[:19]+end[19:]
    else:
        send = 0
        assert samples[:cut] == "1"*cut and "1" not in samples[cut:]
    if send:
        assert launch == (311 if change else 337)
        assert int(data[inlet[launch]][1:][::-1], 2) == PACKET
        assert alarm == 1677*distance+(190 if change else 216)
    else:
        assert launch is None and alarm is None
    return Trace(runner, tuple(commands), flips, prior, samples, contact, generated, launch, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="two binary cells A and V")
    parser.add_argument("--distance", type=int, default=1)
    parser.add_argument("--change", action="store_true", help="toggle S+13 at tick 223")
    parser.add_argument("--cut", type=int, help="erase one held sample on 10")
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--east", help="new periodic tail beginning at B+321")
    args = parser.parse_args()
    verify()
    result = replay(**vars(args))
    for k, (t, tape) in enumerate(result.commands):
        print(f"{k:3}  tick {t:6}  {tape or 'ε'}")
    print(f"{result.runner}  flips {result.flips}  samples {result.samples[:10]}  "
          f"contact {result.contact:#06x}  slot {result.generated}  "
          f"launch {result.launch}  alarm {result.alarm}")
