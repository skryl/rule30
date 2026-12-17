"""Read each zero of any stream of ten-command Pent maps from site -535."""
from argparse import ArgumentParser
from itertools import product

from research.double_relay.port.double_relay_port import PERIOD, intervention
from research.double_relay.port_column.double_relay_port_column import observe
from research.double_relay.port_serial.double_relay_port_serial import install
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.column.double_tape_pent_column import certificate

LAG = 4781
OFFSET = 6034


def alarms(samples):
    """Yield completion ticks online. Only the last 4782 samples are needed."""
    history = bytearray(LAG+1)
    n = len(history)
    for t, bit in enumerate(samples):
        if bit not in ("0", "1"):
            raise ValueError("expected a stream of binary characters")
        history[t % n] = bit == "1"
        if (t >= LAG and history[t % n] and history[(t-LAG) % n]
                and not history[(t-4680) % n] and not history[(t-101) % n]):
            yield t


def serial(w, v, count, bit=1, *, cycle=None, backend="auto"):
    """Read every tick of the serial relay. Optionally flip one generated head."""
    change = None
    if cycle is not None:
        _natural(cycle)
        if bit != 1:
            raise ValueError("the generated-head experiment begins on the live branch")
        change = intervention(1+cycle*(len(w)+len(v)+2))
    part = install(w, v, count, bit, backend=backend)
    data = observe(part, flip=change, backend=backend)
    return list(alarms(data.bits))


def early_maps():
    """Maps where the eleven-bit word has a premature start during loading."""
    for row in product(range(5), repeat=5):
        starts = certificate(row)[2]
        if starts:
            yield row, starts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-maps", action="store_true", help="also enumerate early eleven-bit hits")
    args = parser.parse_args()
    if args.all_maps:
        early = list(early_maps())
        print("Maps with premature short words", len(early), "first example", early[0])
    w, v = "10", "1"
    k = 1
    count = 11
    print("W", w, "V", v, "last observed tick", count*PERIOD-1)
    print("Live seed 11", serial(w, v, count))
    print("Short seed 01", serial(w, v, count, 0))
    print("Live seed, change first regeneration", serial(w, v, count, cycle=k))
