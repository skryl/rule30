"""Unbounded payloads of productive 100 writes on the two-tick Chime reader."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import cover
from research.quick_stop.binary.quick_stop_binary import age
from research.quick_stop.chime.quick_stop_chime import HEADER, PROGRAM, seed
from research.quick_stop.free.quick_stop_free import install, verify
from research.quick_stop.free_look.quick_stop_free_look import observe
from research.general.rule30.rule30 import binary

PAYLOAD = 4096


def tail(data):
    return "000"+"".join(b+"00" for b in binary(data)) if data else ""


def tape(b, data):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return f"0{int(b)}"+tail(data)


def encode(b, data):
    suffix = tail(data)
    z = seed(tape(b, data)[:2])
    if suffix:
        z |= int((suffix+"111")[::-1], 2) << (PAYLOAD-1)
    return install(z)


def decode(x):
    last = x.start+x.data.rfind("1")
    n = max(0, last-4098)
    suffix = "".join(str(x[PAYLOAD+i]) for i in range(n))
    return x[71], suffix[3::3]


def launches(b, data, count):
    """Logical Queue history with physical dates, computed outside the automaton."""
    if count < 0:
        raise ValueError("expected a nonnegative command count")
    w = tape(b, data)
    return tuple((2*(age(i, v)-age(0, w)), phase, v)
                 for i, (phase, v) in enumerate(PROGRAM.states(w, count)))


@dataclass(frozen=True)
class Result:
    source_marked: bool
    source_writer_tick: int | None
    completion: int
    warning: int | None
    stop: int | None
    quiet_from: int | None


def replay(b, data="", *, veto=False, backend="auto"):
    if veto and not b:
        raise ValueError("the veto is defined on writer histories")
    x = encode(b, data)
    assert decode(x) == (b, data)
    top = PAYLOAD+len(tail(data)) if data else HEADER
    path = launches(b, data, 2)
    assert path[0] == (0, 0, tape(b, data))
    assert path[1] == (6, 1, str(int(b))+tail(data))
    done, phase, v = path[2]
    assert phase == 2 and v == tail(data)+("11" if b else "")
    assert done == (10+96*2**len(tail(data)) if b else 18)
    assert ("11" in v) == bool(b)
    assert all("11" not in word for _, _, word in path[:2])
    flip = (6, 77) if veto else None
    _, line = sample(x, [(0, 71, 3), (6, 77, 1)], backend, flip=flip)
    assert line[0][::2] == f"{int(b)}0" and line[1] == str(1-int(b))
    n = 11*70
    headers = [(t, s+t, 5) for t in range(0, n, 2) for s in (HEADER, top)]
    _, raw = sample(x, headers, backend, flip=flip)
    assert set(raw) == {"11100"}
    engine, rows = sample(x, [(t, 0, 36) for t in range(n)], backend, flip=flip)
    report = verify(engine, rows)
    active = bool(b and not veto)
    assert report.stop == (692 if active else None)
    assert observe(rows) == ([(649, 39)] if active else [])
    quiet = None
    if not active:
        quiet = 693 if veto else 440
        assert int(rows[quiet][1:36][::-1], 2) in cover(False)[0][1]
    return Result(bool(b), 6 if b else None, done, 649 if active else None,
                  report.stop, quiet)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="1")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b, veto in ((0, False), (1, False), (1, True)):
        print(b, veto, replay(b, args.data, veto=veto, backend=args.backend))


if __name__ == "__main__":
    main()
