"""Physical westbound Queue reads at fixed sites during each trial.

Each observation is either a single column with two delayed comparisons
or two uncalibrated 10/110/111 classifiers. Both the initial length pass
and the execution pass update from these observations only. The observer
chooses new absolute locations and times between appointments.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, encode, header
from research.compass.tally.compass_tally import calibration
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Plan:
    single: bool = True
    power: int = 0
    missed: int = 0
    arm: int = 0


@dataclass(frozen=True)
class Trial:
    scan: bool
    index: int
    nominal: int
    release: int
    deadline: int
    distances: tuple[int, int]
    sites: tuple[int, ...]
    samples: tuple[tuple[int, int, str], ...]
    answer: str | None


def default(scan, n):
    return Plan()


def _read(q, read, scan, n, nominal, release, plan):
    """Read only the selected columns. The budget never sets the first high."""
    rays = q.distance(3*n+1), q.distance(3*n+2)
    d1, d2 = distances = tuple(r-2 for r in rays)
    near, far = ((d-1)//2 for d in distances)
    sites = release-2-near, release-2-far
    sites = sites[:1] if plan.single or near == far else sites
    start = release+min(near, plan.arm)
    samples = []

    def bit(t, c):
        b = read(t, c)
        samples.append((t, c, b))
        return b

    if plan.single:
        c, = sites
        first = next(t for t in range(start, release+near+1) if bit(t, c) == "1")

        def same(i):
            relative = distances[i]-2*near
            expected = calibration(q.header, rays[i], distances[i]-near+1)
            return int(bit(first+relative, c)) == expected

        answer = "1" if not same(0) else None if same(1) else "0"
    else:
        pulses = [""]*len(sites)
        for t in range(start, release+far+3):
            for i, c in enumerate(sites):
                if pulses[i] not in ("10", "110", "111"):
                    pulses[i] = (pulses[i]+bit(t, c)).lstrip("0")
            if pulses[0] in ("10", "111"):
                answer = "0" if len(sites) == 1 and pulses[0] == "111" else "1"
                break
            if pulses[0] == "110" and pulses[-1] in ("10", "110", "111"):
                answer = None if pulses[-1] == "110" else "0"
                break
        else:
            raise ValueError("no pulse within the trial budget")

    return Trial(scan, n, nominal, release, release+d2+2, distances, sites,
                 tuple(samples), answer)


def windows(observer: Observer, plan=default):
    """Choose the next appointment using only the clock and past outcomes."""
    if observer.tick:
        raise ValueError("need a fresh observer")
    q = observer.board()
    slot = observer.length//observer.size
    nominal = n = cutoff = edge = 0
    scan = True

    def read(t, c):
        return observer.window(t, c-t, c-t+1)

    while True:
        p = plan(scan, n)
        if min(p.power, p.missed, p.arm) < 0:
            raise ValueError("negative plan parameter")
        unit = q.P << (3*n)
        copy = cutoff//(8*unit)+p.missed
        release = nominal+unit*((16 << p.power)*(copy+1)-1)
        trial = _read(q, read, scan, n, nominal, release, p)
        yield trial
        cutoff = trial.deadline
        if scan and trial.answer is None:
            scan = False
            edge = 3*n
            nominal = n = 0
            continue
        if trial.answer is None:
            nominal += 7*unit
            edge += 3
        elif trial.answer == "0":
            nominal += 3*unit
        else:
            nominal += unit
            if not scan:
                offset = slot*(n % observer.size)
                payload = 2*int(q.data[offset:offset+slot][::-1], 2)
                nominal += q.P*(payload << edge)
                edge += payload.bit_length()
        n += 1


def contrast(p, word, n, nominal, copy, *, single=True, power=0, arm=0,
             veto=None, full=False, backend="auto"):
    """Diagnostic at a specified opening, optionally flipping one generated site.

    The appointment is held fixed in both runs. This bypasses the two-pass
    scheduler. Use windows for the actual reader driven by preceding verdicts.
    """
    if min(n, nominal, copy, arm, power) < 0 or (veto is not None and not 0 <= veto <= 2*copy+1):
        raise ValueError("need nonnegative parameters and veto <= 2*copy+1")
    x = encode(p, word, backend)
    q = Observer(x, len(p.rules), len(header(p))).board()
    unit = q.P << (3*n)
    release = nominal+unit*((16 << power)*(copy+1)-1)
    flip = None
    if veto is not None:
        fire = nominal+unit*(3+8*veto)
        flip = fire, fire-q.distance(3*n+2)
    near, far = ((q.distance(3*n+i)-3)//2 for i in (1, 2))
    sites = [release-2-near]
    if not single and far != near:
        sites.append(release-2-far)
    probes = [(t, c, 1) for t in range(release, release+q.distance(3*n+2)+1)
              for c in sites]
    raw = sample(x, probes, backend, flip=flip)[1] if full else moving(x, probes, flip)
    trace = {(t, c): b for (t, c, _), b in zip(probes, raw)}
    return _read(q, lambda t, c: trace[t, c], False, n, nominal, release,
                 Plan(single, power, 0, arm))


if __name__ == "__main__":
    for word, veto in (("0", None), ("00", None), ("01", None), ("0", 5)):
        r = contrast(Program(("1",)), word, 1, 192, 5, veto=veto)
        print(word, "veto" if veto is not None else "ordinary",
              r.sites, r.samples[-3:], "empty" if r.answer is None else r.answer)
