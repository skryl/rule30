"""Raw stencil at external appointments, with independent reference calibration."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from research.track_chime.flights.track_chime_flights import JOBS, compile_runner, fly, install
from research.track_chime.online.track_chime_online import observe

ROOT = REPO_ROOT


@dataclass(frozen=True)
class Station:
    i: int
    unit: int
    depth: int
    phase: int
    one: str
    zero: str
    empty: str

    @property
    def delay(self):
        return 4*self.unit+self.phase


@dataclass(frozen=True)
class Contact:
    i: int
    launch: int
    tick: int
    site: int
    triple: str
    diagonal: str

    @property
    def head(self):
        return decode(self.triple)


def decode(triple):
    if len(triple) != 3 or set(triple)-{"0", "1"}:
        raise ValueError("three binary cells required")
    if "1" in triple[1:]:
        return "E"
    return "1" if triple[0] == "0" else "0"


def diagonal(pair):
    return {"00": "1", "11": "0", "10": "E", "01": "E"}[pair]


def compile_phase(path):
    run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", "-Wall", "-Wextra",
         str(ROOT/"native/track_chime_stencil.cpp"), "-o", str(path)], check=True)


def calibrate(exe, first, last):
    data = run([exe, str(first), str(last)], stdout=PIPE, check=True, text=True).stdout
    result = []
    for line in data.splitlines():
        i, unit, d, phase, one, zero, empty = map(int, line.split())
        result.append(Station(i, unit, d, phase, f"{one:03b}", f"{zero:03b}", f"{empty:03b}"))
    return result


def sample(orbit, row, requests, backend="auto"):
    """Requests contain station and launch only. The tag table is absent."""
    requests = list(requests)
    if not requests:
        return []
    if row.right != "0" or row[15] != 1 or row.start+len(row.data) != 16:
        raise ValueError("need blank eastern half after 15")
    rim = min(15-s.depth for s, _ in requests)
    initial = "".join(str(row[x]) for x in range(rim, 16))
    lines = []
    ticks = []
    for s, n in requests:
        t = n+s.delay
        pos = 15-s.depth-rim
        if n < 0 or (ticks and t <= ticks[-1]):
            raise ValueError("nonoverlapping appointments required")
        ticks.append(t)
        lines.extend((f"{t} {pos} 3", f"{t+1} {pos} 1"))
    payload = initial+"0"*(2*(ticks[-1]+1))+"\n"+"\n".join(lines)+"\n"
    data = run([orbit, backend], input=payload, stdout=PIPE, check=True, text=True)
    samples = data.stdout.splitlines()[1:]
    if len(samples) != 2*len(ticks):
        raise ArithmeticError("incomplete replay")
    contacts = []
    for (s, n), t, xyz, q in zip(requests, ticks, samples[::2], samples[1::2]):
        record = Contact(s.i, n, t, t+15-s.depth, xyz, xyz[0]+q)
        if record.head != diagonal(record.diagonal):
            raise ArithmeticError("local decoders disagree")
        contacts.append(record)
    return contacts


def replay(phase, flights, orbit, launches=1 << 18, backend="auto"):
    rows = [install(w) for _, w in JOBS]
    name, streams = fly(flights, rows, launches, backend)
    visits = [observe(rules, iter(stream))[0] for (rules, _), stream in zip(JOBS, streams)]
    stations = calibrate(phase, 0, max(0, max(map(len, visits))-1))
    result = []
    for row, records in zip(rows, visits):
        contacts = sample(orbit, row, zip(stations, (r.launch for r in records)), backend)
        if [v.head for v in contacts] != [r.head for r in records]:
            raise ArithmeticError("raw contact differs from the online reader")
        result.append(contacts)
    return name, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stations", type=int, help="print calibration only, through this index")
    parser.add_argument("--launches", type=int, default=1 << 18)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        phase = Path(tmp)/"phase"
        compile_phase(phase)
        if args.stations is not None:
            for station in calibrate(phase, 0, args.stations):
                print(station, flush=True)
        else:
            flights = Path(tmp)/"flights"
            compile_runner(flights)
            mode, rows = replay(phase, flights, ROOT/"orbit_fast", args.launches, args.backend)
            print(mode)
            for job, contacts in zip(JOBS, rows):
                print(job)
                for contact in contacts:
                    print(" ", contact, contact.head)
