"""One fixed five-zero detector and a regenerated westbound packet."""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import base, strip
from research.watch_head_canal.landing.watch_head_canal_landing import SPACE, age, frame, phase, tap
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk

PLATE = "".join(str(base(73-25*t)) for t in range(137))
GLITCH = (44, 46, 48, 49, 60, 73)


def detect(trace):
    """No date or reference column."""
    at = trace.find("00000")
    return None if at < 0 else at+4


def replay(z, tick, n=0, *, backend="auto", errors=()):
    _, due = geometry(tick, n)
    t = due-299
    active = walk(z, tick) & 1 == 0
    if errors and not active:
        raise ValueError("diagnostic flips only after an actual arrival")
    if any(i < 75 for i in errors):
        raise ValueError("regeneration allows changes from site 75 eastward")
    x = install(z, tick, n)
    flips = [(t+73, i) for i in errors]
    stop = t+74 if active else due+1
    tests = [(u, 73, 1) for u in range(stop)]
    if active:
        tests.extend((t+73+65*i, 73-19*i-57, 59) for i in range(4))
        tests.extend((r, 0, 1) for r in (due-11, due-10, due))
    engine, rows = sample(x, tests, backend, flips=flips)
    trace = "".join(rows[:stop])
    deviations = tuple(u-t for u, b in enumerate(trace) if b != PLATE[u % 137])
    if deviations != (GLITCH if active else ()):
        raise AssertionError(("unexpected station history", deviations[:10]))
    early = detect(trace)
    if early != (t+47 if active else None):
        raise AssertionError(("wrong five-zero completion", early))
    if active:
        if rows[stop:] != [strip(-57-66, 57)+"01"]*4+["1"]*3:
            raise AssertionError(("regeneration failed", rows[stop:]))
        if (73-25*(t+73)) % 137 != 71:
            raise AssertionError("wrong phase")
        return engine, early, t+73, due
    return engine, None, None, None


def append(app, *, guard=False, n=0, backend="auto"):
    if app not in ("", "0", "1"):
        raise ValueError("single appendant of length zero or one required")
    j = 8 if guard else 7
    t = phase(1, "0"*16, j, app)
    z = frame((t+age(0, "10")) % (2 << j), app) >> (SPACE+tap(j, app))
    return replay(z, 2*(age(1, "0"+app)-age(0, "10")), n, backend=backend)


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("backend, five-zero completion, regenerated 01, site-zero alarm")
    for app in ("0", "1"):
        print("generated", app, append(app, backend=args.backend))
    for index in (0, 1):
        print("absent", index, append("", guard=True, n=index, backend=args.backend))


if __name__ == "__main__":
    main()
