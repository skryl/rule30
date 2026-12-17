"""A one-site Courier payload drives a live Diagonal turn on an unedited Rule 30 orbit."""

from functools import lru_cache

from research.forward_loom.b75_diagonal import forward_loom_b75_diagonal as gate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import _clock
from research.track_chime.courier.track_chime_courier import approach, period, skew, tape

PATCH = (0xd8d1ccfc346ce5e262efacf, 0x445e393025785115be82f72a, 0x1a7d4c64c8cd6c952f2a81dc)
START = 242
ELAPSED = 655
TURN = 1035661


def geometry(lane):
    """The terminal patch depends on the active register, never on the payload."""
    if lane not in range(3):
        raise ValueError("expected an active state")
    d = (0, 2, 3)[lane]
    return d, 99-2*d, 57+9*d


def link(lane):
    _, w, t = geometry(lane)
    _, trace = _clock(PATCH[lane] | (PHASES[2] << w), t)
    return PATCH[lane], w, trace


def lens(lane):
    d, _, _ = geometry(lane)
    face, edges = gate.controls()
    calm = int(face[::-1], 2) | (stock(93, 486) << gate.WIDTH)
    z, early = _clock(calm, 9*d)
    if early != edges[:9*d]:
        raise AssertionError("lens boundary")
    z = z % (1 << gate.WIDTH) | (stock(93-2*d, 2*d) << gate.WIDTH)
    return z, gate.WIDTH + 2*d, edges[9*d:]


def certificates():
    """Rebuild the 12 proof paths for six complete link and lens combinations."""
    for lane in range(3):
        for b, i in enumerate((2, 15)):
            def replay_path(ctrl, packed, n, expected, extent):
                z, w, trace = ctrl(lane)
                out, count, path = _certificate(z | (packed << w), w+n, trace)
                if count < extent or out % (1 << extent) != expected:
                    raise AssertionError((ctrl.__name__, lane, b, out, expected))
                return path

            raw = 90+4*b
            j = gate.OPEN[gate.LABELS[lane]][b]
            yield (lane, b,
                   replay_path(link, PHASES[i], WIDTHS[i], raw, 7),
                   replay_path(lens, raw, 7, PHASES[j], WIDTHS[j]))


@lru_cache(maxsize=6)
def west(lane, hops, pads, phase, stutter, full, target, backend):
    lower = target
    if full:
        from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
        from research.track_chime.beat.track_chime_beat import _wait
        for _ in range(4):
            lower = _wait(1240, lower, backend)
        update = bridge(gate.landing(phase, stutter))
        lower = board(update, 0, lower, backend=backend).data[:-WIDTHS[0]]
    for z, width, edges in (lens(lane), link(lane)):
        lower = preload(lower, len(edges), edges, backend)+word(z, width)
    for _ in range(hops):
        control = tape((9, 131)+(24,)*(10*pads), lower, backend)
        lower = approach(skew(control, backend), backend)
    if len(lower) != len(target)+(TURN if full else ELAPSED)+START+(period(pads)+1)*hops:
        raise AssertionError("geometry")
    return lower


def replay(lane, b, *, hops=1, pads=0, phase=26, stutter=False,
           full=False, east="", right="0", backend="auto"):
    """Verify all hops, the terminal aperture, both raw x=17 bits and western recovery."""
    if b not in (0, 1) or hops < 1 or pads < 0:
        raise ValueError("expected a bit, at least one hop and nonnegative padding")
    d, _, t = geometry(lane)
    target = "1101101001"
    lower = west(lane, hops, pads, phase, stutter, full, target, backend)
    start = START+hops
    row = Row(lower+"0110"+str(b)+east, start-len(lower), right=right)
    at = period(pads)*hops
    j = gate.OPEN[gate.LABELS[lane]][b]
    checks = [(period(pads)*m, start-m, "0110"+str(b)) for m in range(hops+1)]
    checks.extend(((at+t, gate.PORT+11*d, word(90+4*b, 7)),
                   (at+t+2*d+2, gate.PORT+11*d+2, str(b)),
                   (at+ELAPSED, 0, word(PHASES[j], WIDTHS[j])),
                   (at+ELAPSED+7, 17, str(b)), (at+ELAPSED+8, 17, "1")))
    if full:
        label = gate.LABELS[gate.advance(phase, lane, b, stutter)]
        checks.append((at+TURN, -len(target), target+word(PHASES[label], WIDTHS[label])))
    else:
        checks.append((at+ELAPSED, -len(target), target))
    checks.sort()
    engine, values = sample(row, [(tick, x, len(s)) for tick, x, s in checks], backend)
    for check, value in zip(checks, values):
        if value != check[2]:
            raise AssertionError((check, value))
    return engine, at+ELAPSED, j



BURSTS = tuple(8+1111*i+j for i in range(58) for j in (0, 64360, 64361))


def detect(column, *, dense=False):
    """The fixed rolling detector, with no launch time or distance parameter."""
    from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import detect as ordinary
    matches = ordinary(column, dense=dense)
    if dense:
        return matches
    return tuple(t for t in matches if all(column[t+j] == "1" for j in BURSTS))


def trace(lane, b, *, hops=1, phase=26, stutter=False, east="", backend="auto"):
    """Replay every tick through the first possible complete stationary detection."""
    from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import SITE, LENGTH
    if b not in (0, 1) or hops < 1:
        raise ValueError("expected a bit and at least one hop")
    extent = gate.MARK+LENGTH
    target = gate.west((phase+gate.SLOT)%35, "", backend, stutter)[SITE-extent:]
    lower = west(lane, hops, 0, phase, stutter, True, target, backend)
    row = Row(lower+"0110"+str(b)+east, START+hops-len(lower))
    epoch = period(0)*hops+TURN
    engine, values = sample(row, ((t, SITE, 1) for t in range(epoch+extent)), backend)
    column = "".join(values)
    hits = detect(column)
    expected = (epoch+gate.MARK,) if gate.advance(phase, lane, b, stutter) == 3 else ()
    if hits != expected or detect(column, dense=True) != expected:
        raise AssertionError((lane, b, hits, expected))
    return engine, len(column), hits


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--hops", type=int, default=1)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--alarm", action="store_true", help="scan every tick for both state-2 inputs")
    args = cli.parse_args()
    if args.alarm:
        for b in (0, 1):
            print(2, b, trace(2, b, hops=args.hops), flush=True)
        raise SystemExit
    for lane in range(3):
        for b in (0, 1):
            print(lane, b, replay(lane, b, hops=args.hops, full=args.full), flush=True)
