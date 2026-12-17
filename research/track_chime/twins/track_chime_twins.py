"""Read a single empty bit and its adjacent payload at selected visits."""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from research.track_chime.flights.track_chime_flights import JOBS, compile_runner, fly, install
from research.track_chime.online.track_chime_online import observe
from research.track_chime.stencil.track_chime_stencil import ROOT, Station, calibrate, compile_phase, sample


@dataclass(frozen=True)
class Slot:
    i: int
    depth: int
    delay: int


def lead(station: Station):
    # The empty triple has at least one high among its two eastern
    # cells. If only the far one is high it raises the nearer next tick.
    if "1" not in station.empty[1:]:
        raise ArithmeticError("unqualified phase")
    return station.phase + (station.empty[1] == "0")


def appointment(station, k):
    if k < 0:
        raise ValueError("attempts start at zero")
    return Slot(station.i, station.depth, lead(station)+4*k*station.unit)


def classify(pair):
    if pair[1] == "1":
        return "E"
    return "1" if pair[0] == "0" else "0"


@dataclass(frozen=True)
class Attempt:
    tick: int
    east: int
    pair: str


@dataclass(frozen=True)
class Witness:
    i: int
    launch: int
    crossing: int
    first_change: int
    attempts: tuple[Attempt, ...]

    @property
    def head(self):
        return classify(self.attempts[0].pair)


def check(orbit, row, requests, retries=2, backend="auto"):
    """The raw runner receives an initial row and coordinates only."""
    if retries < 0:
        raise ValueError("negative retry count")
    requests = list(requests)
    trial = []
    for k in range(retries+1):
        points = [(appointment(s, k), n) for s, n in requests]
        contacts = sample(orbit, row, points, backend)
        trial.append([Attempt(c.tick, c.site+1, c.triple[:2]) for c in contacts])

    # Independently check the phase-free race by testing every tick
    # from launch through the pilot contact, including the endpoints.
    points = [(Slot(s.i, s.depth, t), n) for s, n in requests
              for t in range((s.depth-1)//2+1)]
    physical = iter(sample(orbit, row, points, backend))
    result = []
    for (s, n), attempts in zip(requests, zip(*trial)):
        end = (s.depth-1)//2
        frames = [next(physical) for _ in range(end+1)]
        first = next(t for t, c in enumerate(frames) if c.diagonal[0] != c.diagonal[1])
        witness = Witness(s.i, n, end, first, attempts)
        if any(r.pair != attempts[0].pair for r in attempts):
            raise ArithmeticError("two-site retry changed")
        if (first < end) != (witness.head == "E"):
            raise ArithmeticError("race disagrees with the empty bit")
        if witness.head != "E" and any(c.diagonal[0] != attempts[0].pair[0] for c in frames):
            raise ArithmeticError("unstable live head")
        result.append(witness)
    return result


def replay(phase, flights, orbit, launches=1 << 18, retries=2, backend="auto"):
    rows = [install(w) for _, w in JOBS]
    name, streams = fly(flights, rows, launches, backend)
    visits = [observe(rules, iter(stream))[0] for (rules, _), stream in zip(JOBS, streams)]
    stations = calibrate(phase, 0, max(0, max(map(len, visits))-1))
    result = []
    for row, records in zip(rows, visits):
        req = zip(stations, (r.launch for r in records))
        spots = check(orbit, row, req, retries, backend)
        if [v.head for v in spots] != [r.head for r in records]:
            raise ArithmeticError("raw pair and observer disagree")
        result.append(spots)
    return name, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--launches", type=int, default=1 << 18)
    parser.add_argument("--retries", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        phase, flights = Path(tmp)/"phase", Path(tmp)/"flights"
        compile_phase(phase)
        compile_runner(flights)
        mode, rows = replay(phase, flights, ROOT/"orbit_fast",
                            args.launches, args.retries, args.backend)
        print(mode)
        for job, records in zip(JOBS, rows):
            print(job)
            for witness in records:
                print(" ", witness.head, witness)
