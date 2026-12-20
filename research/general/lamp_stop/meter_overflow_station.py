"""A recurring Three register starts a programmable stationary controller."""

from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit_three as three
from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.lamp_stop import meter_overflow
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

J = contact.CONTACT
TICK = contact.write.PERIOD


@lru_cache(maxsize=6)
def shared(script, mode="wrap", invert=0):
    """Prepare all sites below the literal inputs without seeing their values."""
    if (mode, invert) not in meter_overflow.CHOICES:
        raise ValueError("invalid mode or polarity")
    plate, pairs = meter_overflow.CHOICES[mode, invert]
    station = contact.launch(script)
    ticks = len(pairs)
    data = _inverse("1"+station.data, ticks, pairs)[1:] + f"{plate:0{ticks+1}b}"
    return station.start-4*ticks, data, ticks


def install(k, script, mode="wrap", invert=0):
    start, data, _ = shared(script, mode, invert)
    source = three.compact(k)
    return Row(data + source.data, start, "10", source.right)


@dataclass(frozen=True)
class Result:
    engine: str
    operand: int
    generated: int
    contact: int
    register: str
    controls: str
    reports: tuple[int, ...]
    next_input: int | None
    next_output: int | None


def replay(k, script, mode="wrap", invert=0, *, flip_high=False, flip_contact=False,
           flip_control=None, extra=0, reuse=False, backend="auto"):
    """Read every detector window, plus the source, contact, and generated controls.

    Diagnostic flips apply immediately after sampling. The first two affect
    the contact or its source. The third chooses an instruction index, with
    pin at age 142. In a serial comparison, digit i uses instruction 4*i+2.
    """
    if extra < 0 or int(flip_high)+int(flip_contact)+(flip_control is not None) > 1:
        raise ValueError("choose nonnegative extra ticks and at most one intervention")
    row = install(k, script, mode, invert)
    _, _, d = shared(script, mode, invert)
    boot = d+contact.DELAY
    flip = None
    if flip_high:
        flip = 5, J+6
    if flip_contact:
        flip = d, J
    if flip_control is not None:
        if flip_control not in range(len(script)):
            raise ValueError("control index out of range")
        flip = boot+TICK*flip_control+142, -10
    src = [(t, J+t+1, 5) for t in (0, 5)]
    if reuse:
        src.extend((t, J+t+1, 5) for t in (three.PERIOD, three.PERIOD+5))
    inlet = d, J, 1
    regs = [(boot+TICK*i, -19, 1) for i in range(len(script)+1)]
    controls = [(boot+TICK*i+142, -10, 1) for i in range(len(script))]
    alerts = [(t, contact.write.SITE, len(contact.write.WORD))
              for t in range(boot+TICK*len(script)+extra+1)]
    windows = sorted(src+[inlet]+regs+controls+alerts)
    engine, cells = sample(row, windows, backend, flip=flip)
    reads = dict(zip(windows, cells, strict=True))
    words = [three.read(reads[s]) for s in src]
    return Result(engine, words[0], words[1], int(reads[inlet]),
                  "".join(reads[s] for s in regs), "".join(reads[s] for s in controls),
                  tuple(w[0] for w in alerts if reads[w] == contact.write.WORD),
                  words[2] if reuse else None, words[3] if reuse else None)


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int, choices=range(8))
    code = cli.add_mutually_exclusive_group(required=True)
    code.add_argument("--script", help="R read, F flip, H hold, 0 or 1 write")
    code.add_argument("--subtract", type=int, nargs=3, metavar=("WIDTH", "A", "B"))
    code.add_argument("--add", type=int, nargs=3, metavar=("WIDTH", "A", "B"))
    cli.add_argument("--mode", choices=("wrap", "high"), default="wrap")
    cli.add_argument("--invert", action="store_true")
    cli.add_argument("--reuse", action="store_true")
    cli.add_argument("--extra", type=int, default=0)
    intervention = cli.add_mutually_exclusive_group()
    intervention.add_argument("--flip-high", action="store_true")
    intervention.add_argument("--flip-contact", action="store_true")
    intervention.add_argument("--flip-control", type=int, metavar="INSTRUCTION")
    args = cli.parse_args()
    script = args.script
    if script is None:
        script = contact.write.block(*(args.add or args.subtract), subtract=bool(args.subtract),
                                     serial=True)+"R"
    print(script)
    print(replay(args.k, script, args.mode, args.invert, reuse=args.reuse,
                 flip_high=args.flip_high, flip_contact=args.flip_contact,
                 flip_control=args.flip_control, extra=args.extra))
