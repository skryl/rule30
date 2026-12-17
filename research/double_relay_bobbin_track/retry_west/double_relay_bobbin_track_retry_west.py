"""Two fixed sites during one westward flight on the unchanged Queue row.

The moving reader selects the command, launch tick and receiver location.
The race itself accepts exactly when the first nonzero pair is 01.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, encode, header
from research.double_relay_bobbin_track.retry.double_relay_bobbin_track_retry import default, windows
from research.general.orbits.orbits import sample, cone
from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Flight:
    opening: int
    ready: int
    distance: int
    near_distance: int
    far_distance: int
    veto: tuple[int, int]
    release: int
    left: int
    diagonal: str
    pair: tuple[str, ...]
    stations: tuple[tuple[str, ...], tuple[str, ...]]
    races: tuple[tuple[str, ...], tuple[str, ...]]

    def winners(self, arm=0):
        """Each receiver decides on the first nonzero pair."""
        if arm < 0:
            raise ValueError("negative arming delay")
        return tuple(next((w for w in race[arm:] if w != "00"), None)
                     for race in self.races)

    def first(self, arm=0):
        """The receiver waits only for a departure from 00."""
        if arm < 0:
            raise ValueError("negative arming delay")
        return next((self.release+i, w) for i, w in enumerate(self.pair)
                    if i >= arm and w != "00")

    def timed(self):
        d = self.distance
        return (self.pair[:d] == ("00",)*d and self.pair[d:d+2] == ("01", "11")
                and self.pair[d+2][0] == "1")

    def knocks(self, arm=0):
        if arm < 0:
            raise ValueError("negative arming delay")

        def receipt(trace):
            for i in range(arm, len(trace)-2):
                if trace[i][1] == "1":
                    return trace[i+1][0] == trace[i+2][0] == "1"
            return None

        return tuple(receipt(w) for w in self.stations)


def moving(row, probes, flip):
    """Exact clipped evolution. All retained rays depend only on rays to the east."""
    lo = min(site-t for t, site, _ in probes)
    end = max(row.start+len(row.data), max(site-t+w for t, site, w in probes))
    if flip is not None:
        lo = min(lo, flip[1]-flip[0])
    if row.right != "0":
        raise ValueError("expected the Queue's blank eastern exterior")
    z = int(cone(row, lo, end)[::-1], 2)
    now = 0
    out = []
    for t, site, width in probes:
        if flip is not None and flip[0] < t:
            now, z = flip[0], evolve(z, flip[0]-now) ^ (1 << (flip[1]-flip[0]-lo))
            flip = None
        z = evolve(z, t-now)
        now = t
        out.append(f"{z >> (site-t-lo) & ((1 << width)-1):0{width}b}"[::-1])
    return out


def flight(p, word, n, d, *, copy, power=1, veto=None, change=False,
           plan=default, backend="auto", full=False):
    """Use the same raw read schedule regardless of the received value.

    The veto position is a separate diagnostic. It is sampled before a
    possible edit. Set veto to a fixed ordinal to test multiple later copies.
    """
    veto = copy if veto is None else veto
    if min(n, d, veto) < 0 or power < 1 or copy < veto:
        raise ValueError("need nonnegative parameters, power >= 1 and veto <= copy")
    x = encode(p, word, backend)
    obs = Observer(x, len(p.rules), len(header(p)))
    q = obs.board()
    v = next(r for r in windows(obs, plan) if not r.scan and r.index == n)
    j = 3*n
    unit = q.P << j
    d1 = q.distance(j+1)-2
    d2 = q.distance(j+2)-2
    if 2*d < d2 or 2*d+3 >= q.distance(j+3+power)-2:
        raise ValueError("the corridor does not cover this flight")
    fire = v.nominal+unit*(3+8*veto)
    T = v.nominal+unit*((8 << power)*(copy+1)-1)
    if not v.end < fire < T:
        raise ValueError("select a later copy after the command reads")
    site = fire-q.distance(j+2)
    left = T-2-d-1
    a, b = T-2-d1//2, T-2-d2//2
    c, e = T-3-(d1+1)//2, T-3-(d2+1)//2
    lo, hi = min(a, b, c, e, left), max(a, b, c, e, left)+2
    probes = [(fire+i, site+i, 1) for i in range((d2+1)//2+1)]
    probes.extend((T+i, lo, hi-lo) for i in range(d+3))
    flip = (fire, site) if change else None
    if full:
        _, raw = sample(x, probes, backend, flip=flip)
    else:
        raw = moving(x, probes, flip)
    diagonal = "".join(raw[:-d-3])

    def strip(pos):
        return tuple(s[pos-lo:pos-lo+2] for s in raw[-d-3:])

    return Flight(v.nominal, v.end, d, d1, d2, (fire, site), T, left,
                  diagonal, strip(left), (strip(a), strip(b)), (strip(c), strip(e)))


if __name__ == "__main__":
    for w, edit in (("0", False), ("00", False), ("01", False), ("0", True)):
        trial = flight(Program(("1",)), w, 1, 12, copy=5, change=edit)
        print(w, "veto" if edit else "ordinary", trial.first(),
              "sites", trial.left, trial.left+1, "knocks", trial.knocks())
