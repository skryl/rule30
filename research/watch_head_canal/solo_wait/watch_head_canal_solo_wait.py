"""A Rule 30 site-zero alarm after repeated 22-tick returns to one socket."""
from argparse import ArgumentParser

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, WEST_TAIL
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import B, C, LOCKED

BRIDGE = 0x3542ff139c3f7ff2a9c7f2a
SOCKET = 0xe042ff139c3f7ff2a9c7f2a
KEY = 0x2e2047
START = 0xa6d4e4e1d97ea29f5d530128911bb8b6e042ff139c3f7ff2a9c7f2a
CONTROL = START ^ (1 << 133)
CODES = ("01", "100", "1111", "00001", "11001", "00101", "11101",
         "001100", "000001", "001001", "101001", "0010000", "1010001")


def hop(head, suffix):
    """Next 92 cells after 11 ticks, with the full 12-bit extension."""
    if head not in (BRIDGE, SOCKET) or not 0 <= suffix < 4096:
        raise ValueError("expected a bridge or socket and twelve input bits")
    z = 0xc2ce6 | (head << 22) | (suffix << 114)
    for _ in range(11):
        z ^= (z >> 1) | (z >> 2)
    if z & 4095 != 0x30b:
        raise AssertionError("west plate changed")
    return (z >> 12) & ((1 << 92)-1)


def table():
    """The seven nearest input bits classify the exact bridge."""
    accepts = []
    for s in range(128):
        ok = bits(s, 7).startswith(CODES)
        for x in range(s, 4096, 128):
            if (hop(SOCKET, x) == BRIDGE) != ok or hop(BRIDGE, x) != SOCKET:
                raise AssertionError((s, x))
        if ok:
            accepts.append(s)
    return accepts


def replay(case="send", site=137, suffix="", backend="auto"):
    """Return engine, successive seven-bit reads, final state and first break.

    Only veto performs an intervention. It lowers the sampled high after
    reading tick 176. In the returned reads we show the resulting low.
    """
    if site < 137 or case not in ("send", "control", "veto"):
        raise ValueError("expected site ≥137 and send, control or veto")
    seed = CONTROL if case == "control" else START
    row = Row(bits(seed, 512)+binary(suffix), site, WEST_TAIL)
    requests = []
    end = 407+142+65*((site+40)//19+1)
    for t in range(end+1):
        requests.append((t, 0, 1))
        if t <= 407 and t % 11 == 0:
            requests.append((t, site+t//11, 114))
    edit = (176, site+108) if case == "veto" else None
    engine, samples = sample(row, requests, backend, flip=edit)
    trace = "".join(s for s in samples if len(s) == 1)
    alarm = next((t for t in range(137, len(trace))
                  if trace[t] != trace[t-137]), None)
    records = [s for s in samples if len(s) == 114]
    if case == "veto":
        assert records[16][92] == "1"
        records[16] = records[16][:92] + "0" + records[16][93:]
    reads = []
    for t in range(0, len(records), 2):
        if records[t][:92] != bits(SOCKET, 92):
            break
        reads.append(records[t][92:99])
        if reads[-1].startswith(CODES):
            assert records[t+1][:92] == bits(BRIDGE, 92)
        else:
            break
    end_lap, state = {"send": (30, C), "control": (37, LOCKED),
                      "veto": (35, LOCKED)}[case]
    if case == "send":
        assert records[16][92:] == bits(KEY, 22)
        assert records[29][:35] == bits(B, 32)+"001"
    if records[end_lap][:32] != bits(state, 32) or (alarm is None) != (state == LOCKED):
        raise AssertionError((case, end_lap, state, alarm))
    return engine, reads, 11*end_lap, alarm


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=int, default=137)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"),
                        default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    print("bridge codes:", len(table()), "of 128")
    for case in ("send", "control", "veto"):
        engine, reads, exit_tick, alarm = replay(case, args.site, args.suffix, args.backend)
        print(case, engine, "exit", exit_tick, "first clock break", alarm)
        print("  ", *reads)


if __name__ == "__main__":
    main()
