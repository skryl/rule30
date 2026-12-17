"""Twenty autonomous listening returns with two generated Rule 30 controls."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, WEST_TAIL
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import B, C, LOCKED
from research.watch_head_canal.solo_wait.watch_head_canal_solo_wait import BRIDGE, CODES, SOCKET

SOURCE = 0x1a581adf6428f6a9bad765d56cea5af7613e79a3a2cc158b641cec084df9bd2e042ff139c3f7ff2a9c7f2a
GATE = 0x639cc20a9955792e042ff139c3f7ff2a9c7f2a
SIDE = 0x0542ff139c3f7ff2a9c7f2a


class Result(NamedTuple):
    engine: str
    first: int
    second: int
    exit_tick: int
    alarm: int | None
    snapshots: tuple[str, ...]


def replay(value, site=137, suffix="", backend="auto", change=0):
    """A single orbit starting at the edge contact.

    For either intervention the returned pin is the value after the
    edit. The unedited case has change=0. The Track clock before the
    selected command is outside this local replay.
    """
    if value not in (0, 1) or site < 137 or change not in (0, 396, 440):
        raise ValueError("expected bit, site ≥137, and change 0, 396 or 440")
    row = Row(bits(SOURCE, 342)+str(int(value))+binary(suffix), site, WEST_TAIL)
    edit = {0: None, 396: (396, site+188), 440: (440, site+164)}[change]
    requests = []
    stop = 638+142+65*((site+60)//19+1)
    for t in range(stop+1):
        requests.append((t, 0, 1))
        if t <= 638 and t % 11 == 0:
            requests.append((t, site+t//11, 153))
    engine, samples = sample(row, requests, backend, flip=edit)
    trace = "".join(s for s in samples if len(s) == 1)
    alarm = next((t for t in range(137, len(trace)) if trace[t] != trace[t-137]), None)
    records = [s for s in samples if len(s) == 153]
    assert records[36] == bits(GATE, 152)+str(1-int(value))
    first = int(records[36][152]) ^ int(change == 396)
    second = int(records[40][124]) ^ int(change == 440)
    for k in range(21):
        even = records[2*k]
        assert even[:92] == bits(SOCKET, 92)
        if k == 20:
            break
        odd = records[2*k+1]
        if k == 10:
            assert even[92:102] == bits(0x227, 10)
            assert odd[:95] == bits(SIDE, 92)+"110"
        else:
            assert even[92:99].startswith(CODES)
            assert odd[:92] == bits(BRIDGE, 92)
    assert second == (int(value) ^ int(bool(change)))
    if second == 0:
        assert records[57][:35] == bits(B, 32)+"001"
        assert records[58][:32] == bits(C, 32)
        exit_tick = 638
    else:
        assert records[55][:32] == bits(LOCKED, 32)
        exit_tick = 605
    if (alarm is None) != bool(second):
        raise AssertionError((value, change, alarm))
    return Result(engine, first, second, exit_tick, alarm, tuple(r[:124] for r in records[:41]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=int, default=137)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    print("engine input edit pin396 pin440 exit first_break")
    for value in range(2):
        for t in (0, 396, 440):
            r = replay(value, args.site, args.suffix, args.backend, t)
            print(r.engine, value, t, r.first, r.second, r.exit_tick, r.alarm)


if __name__ == "__main__":
    main()
