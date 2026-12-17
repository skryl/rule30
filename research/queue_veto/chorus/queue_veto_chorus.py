"""Wire a Flare pin to a Vane latch on a single autonomous Rule 30 row.

The short checks run through the first label.  --full follows the sparse
fixed-site readout as well.  --tapes uses two actual Penta openings rather
than arbitrary short pin contacts.  The general source proof is in Lean.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.flare.pin.flare_pin import KEY, bit, step
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import cone, sample
from research.penta.chorus.penta_chorus import contact, deadline, mount, opening
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, SITE, pattern
from research.track_chime.vane.track_chime_vane import SLOT, START, west
from research.track_chime.octet import track_chime_octet as gate


LAG = 1 + 2*SLOT + START - gate.ARRIVAL
SHIFT = 279
PORT = SHIFT+2


@lru_cache(maxsize=4)
def panel(horizon, full=False, backend="auto"):
    """One common western adapter, using only public Flare phases."""
    face, _ = gate.controls()
    if full:
        # Recover the whole arrival face and its western continuation.
        data = west(backend)
        x = Row(data + word(PHASES[5], WIDTHS[5]), -len(data))
        lo = x.start + gate.ARRIVAL
        _, (face,) = sample(x, [(gate.ARRIVAL, lo, gate.PORT-lo)], backend)
        if not face.endswith(gate.controls()[0]):
            raise AssertionError("incorrect western edge")
    template = preload(face+"0110", 1, (1,), backend)+"10"
    d = deadline(horizon)
    pairs = tuple(bit(40-d+40*i) + 2*bit(41-d+40*i) for i in range(143))
    return preload(template, d, pairs, backend)


def assemble(z, horizon, tick, full=False, backend="auto"):
    x = mount(z, horizon, tick)
    y = panel(horizon, full, backend)
    lo = 2-deadline(horizon)
    return Row(y + cone(x, lo, x.start+len(x.data)), SHIFT+lo-len(y), right=x.right)


def replay(z, horizon, tick, *, full=False, diagnostic=False, backend="auto"):
    x = assemble(z, horizon, tick, full, backend)
    a, d = SHIFT + contact(horizon, tick), deadline(horizon)
    for _ in range(tick):
        z = step(z)
    stored = bool(z & 1) ^ diagnostic
    label = gate.HIGH if stored else gate.LOW
    expected = {
        (tick, a-len(KEY), len(KEY)+1): KEY+str(z & 1),
        (d-11, PORT, 1): "1",
        (d, PORT, 1): "0" if stored else "1",
        (d+1, gate.PORT, 5): "01101" if stored else "01100",
        (d+1+gate.TICKS, 0, WIDTHS[label]): word(PHASES[label], WIDTHS[label]),
    }
    points = list(expected)
    if full:
        points += [(d+LAG+i, SITE, 1) for i in (*range(7), *PROBES)]
    points.sort()
    engine, result = sample(x, points, backend, flip=(tick, a) if diagnostic else None)
    actual = dict(zip(points, result, strict=True))
    for point, value in expected.items():
        if actual[point] != value:
            raise AssertionError((point, actual[point], value))
    alarm = None
    if full:
        alarm = all(actual[d+LAG+i, SITE, 1] == pattern()[i] for i in (*range(7), *PROBES))
        if alarm != stored:
            raise AssertionError(("incorrect alarm", alarm))
    return engine, z & 1, label, alarm


def tape(raw, backend="auto"):
    """A genuine command-zero head installation on the small Penta header."""
    if raw not in ("", "1"):
        raise ValueError("expected empty or one")
    z, t = opening(raw)
    check = replay(z, 3329, t, backend=backend)
    if check[1] != (raw == "1"):
        raise AssertionError("incorrect head")
    return check


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--tapes", action="store_true")
    args = parser.parse_args()
    if args.tapes:
        for w in ("", "1"):
            print(repr(w), tape(w), flush=True)
    else:
        for change in (False, True):
            print("diagnostic" if change else "normal",
                  replay(1, 1, 1, full=args.full, diagnostic=change), flush=True)
