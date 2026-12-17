"""One selected sample, a common miss and an autonomous retry decision."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, WEST_TAIL
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import B, LOCKED

SEED = 0x455f8f9322a9c7f2a


def postpone(extra):
    """The three checked right prefixes that postpone a genuine low."""
    if not 0 <= extra < 512:
        raise ValueError("expected nine bits")
    return extra % 64 == 50 or extra % 128 == 82 or extra == 18


class Report(NamedTuple):
    engine: str
    pins: str
    slots: str
    alarm: int | None


def replay(value, extra, site=137, suffix="", backend="auto", edit=None):
    """Trace the raw launch checks and site-zero clock on the same orbit."""
    if value not in (0, 1) or site < 137 or edit not in (None, "inhibit", "advance"):
        raise ValueError("use a bit, site ≥137, and an optional edit of inhibit or advance")
    late = postpone(extra) and not value
    if edit == "advance" and not late:
        raise ValueError("only a naturally delayed launch can be advanced")
    row = Row(bits(SEED, 71)+str(value)+bits(extra, 9)+binary(suffix), site, WEST_TAIL)
    last = 325+65*((site+30)//19+2)
    probes = [(t, 0, 1) for t in range(last+1)]
    probes.extend((t, site+t//11, 44) for t in (55, 77, 99))
    change = (55, site+(43 if edit == "inhibit" else 48)) if edit else None
    name, raw = sample(row, sorted(probes), backend, flip=change)
    trace = "".join(s for s in raw if len(s) == 1)
    alarm = next((i for i in range(137, len(trace)) if trace[i] != trace[i-137]), None)
    first, second, third = [s for s in raw if len(s) == 44]
    pins = first[38]+first[43]
    assert first[:35] == bits(B, 35) and pins == str(value)+str(int(not late))
    mute = bool(value) ^ (edit == "inhibit")
    if mute:
        assert second[:32] == bits(LOCKED, 32) and alarm is None
        slots = "miss lock"
    elif late and edit is None:
        assert second[:35] == bits(B, 35) and third[:35] == bits(B | 4 << 32, 35)
        assert alarm is not None
        slots = "miss miss send"
    else:
        assert second[:35] == bits(B | 4 << 32, 35) and alarm is not None
        slots = "miss send"
    return Report(name, pins, slots, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=int, default=137)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    args = parser.parse_args()
    for value, extra in [(0, 0), (0, 18), (1, 18)]:
        for edit in (None, "inhibit", "advance"):
            if edit == "advance" and (value or not postpone(extra)):
                continue
            print(value, bits(extra, 9), edit, replay(value, extra, args.site,
                                                      args.suffix, args.backend, edit))
