"""A selected Quiet command meets the real eastern 11 before dispatch."""
from dataclasses import dataclass

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import Plan, _date, _pair, schedule
from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, strip, WEST_TAIL
from research.general.rule30.rule30 import Row
from research.watch_head_canal.solo.watch_head_canal_solo import adapter, geometry
from research.watch_head_canal.welcome.watch_head_canal_welcome import PLATE, detect


def _west(z, t, target):
    """Invert from a waiting wall using only dates 0,...,t-1 on two rays."""
    a = b = 0
    for s in range(t):
        a |= (z & 1) << s
        b |= ((z >> 1) & 1) << s
        if s+1 < t:
            z ^= (z >> 1) | (z >> 2)
    mask = (1 << t)-1
    shifts = tuple(1 << j for j in range((t-1).bit_length()))
    raw = bytearray(len(target))
    for j in range(len(target)-1, -1, -1):
        x = a | b
        for shift in shifts:
            x ^= x >> shift
        if target[j] == "1":
            x ^= mask
        a, b = x, a
        raw[j] = 48+(a & 1)
    return raw.decode("ascii")


@dataclass(frozen=True)
class Installation:
    plan: Plan
    row: Row
    opening: int
    site: int
    gate: int
    port: int
    due: int
    bias: int


def mount(p, *, polarity=1):
    """Read the chosen polarity. Placement uses the gap and date only."""
    if p.command < 1 or not p.armed or polarity not in (0, 1):
        raise ValueError("enabled Quiet rank >=1 and one polarity required")
    d = p.rank-1
    m = d//4-1
    pad = 1 if d % 4 == 3 else 2
    t = p.tick+2
    duration = 2*m+4
    T = t+duration
    j, due = geometry(T, p.n)
    head = j-duration+pad
    cut = j-32-42*T
    # One optional initial aperture flip calibrates the selected polarity.
    bias = int((d % 4 == 0) != polarity)
    z = int(bits(_pair(_date(p.start-1, p.command)), p.rank+1), 2) ^ bias
    target = strip(cut-24*t, 41*t)+adapter(1, duration)+"10"[:pad]
    west = strip(0, cut)+_west(z, t, target)
    if len(west) != head-t or t % 2:
        raise AssertionError("wrong phase or cut")
    x = Row(west+bits(z, p.rank+1), 0, WEST_TAIL)
    return Installation(p, x, t, head, T, j, due, bias)


@dataclass(frozen=True)
class Verdict:
    at: tuple
    head: int
    contact: str
    meeting: tuple
    launch: tuple
    first: int | None
    trip: str
    flips: tuple


def replay(c, *, edits=(), merged=False, backend="auto"):
    """External interventions are optional. Epoch zero is the real command."""
    t, a, T, j = c.opening, c.site, c.gate, c.port
    k, d = c.plan.command, c.plan.rank-1
    shift = a-t+c.plan.rank
    prior = [(s+1, q+shift+1, 1) for s, q, _ in c.plan.prior]
    contact = (t, a, d+2)
    collision = (T-2, j-2, 4)
    launch = (T, j, 3)
    station = [(s, 73, 1) for s in range(c.due-220)]
    downstream = [(s, 0, 1) for s in (c.due-11, c.due-10, c.due)]
    guard = [(s, j-T+s+3, 1) for s in range(t, T-1)] if d % 4 == 0 else []
    windows = sorted(set(prior+[contact, collision, launch]+station+downstream+guard))
    changes = []
    for i, side in edits:
        if (i, side) != (0, 0) and (d % 4 > 1 or i < 0 or i > d//4-1 or side not in (0, 1)):
            raise ValueError("edits beyond the command require two aligned rails")
        q = a+2*i if not side else a+4*(d//4)-2*i
        changes.append((t+2*i, q))
    if merged:
        if changes or d % 4:
            raise ValueError("generated-site intervention needs a solitary edit and gap divisible by four")
        changes.append((T-2, j))
    changes.sort()
    _, vals = sample(c.row, windows, backend, flips=changes)
    raw = dict(zip(windows, vals))
    if any(int(raw[g]) != b for g, (_, _, b) in zip(prior, c.plan.prior)):
        raise AssertionError(("lost an earlier head", k))
    face = raw[contact]
    if face[1:] != "0"*(d-1)+"11":
        raise AssertionError(("missing raw pair", face))
    active = (int(face[0]) == int(d % 4 == 0)) ^ bool(len(changes) % 2)
    if d % 4 == 0 and (not changes or merged):
        if "".join(raw[w] for w in guard) != "0"*(T-t-2)+"1":
            raise AssertionError("not the first contact on offset three")
        if raw[collision][2] != str((1-active) ^ int(merged)):
            raise AssertionError("collision did not generate the read bit")
    if int(raw[launch][0]) != 1-active:
        raise AssertionError(("wrong launch", raw[launch]))
    trace = "".join(raw[s] for s in station)
    first = detect(trace)
    if first != (c.due-252 if active else None):
        raise AssertionError(("wrong site 73 outcome", first))
    if not active and any(b != PLATE[s % 137] for s, b in enumerate(trace)):
        raise AssertionError("disturbed quiet control")
    trip = "".join(raw[w] for w in downstream)
    if active and trip != "111":
        raise AssertionError("no output at site 0")
    return Verdict((t, a), int(face[0]) ^ c.bias, face, (*collision[:2], raw[collision]),
                   (T, j, raw[launch]), first, trip, tuple(changes))


def main():
    if not EXE.is_file():
        raise SystemExit("make orbit_fast for the full literal run")
    c = mount(schedule("1", ("000001", ""), 6))
    for ps in [(), ((0, 0),), ((3, 1),), ((1, 0), (3, 1))]:
        print(replay(c, edits=ps))
    print(replay(c, merged=True))


if __name__ == "__main__":
    main()
