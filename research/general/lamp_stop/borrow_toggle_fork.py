"""Feed a moving five-input gate into a stationary register and arithmetic."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.lamp_stop import borrow_toggle_write as write
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse


def date(k):
    if k < 0:
        raise ValueError("negative flight count")
    return 14+2*k


def sign_site(k, tick):
    if not 8 <= tick <= date(k):
        raise ValueError("the sign is in flight from tick 8 through arrival")
    return 7+date(k)-tick


def rim(k):
    return date(k)-1


@lru_cache(maxsize=8)
def receiver(script, k):
    t = date(k)
    patch = contact.launch(script)
    return _inverse("1"+patch.data, t, "0"*(t-4)+"3211")[1:]


def mount(row, script, k):
    """Install one western receiver without examining or changing the eastern data."""
    t = date(k)
    if row.start != rim(k) or set(row.left) != {"0"}:
        raise ValueError("start the blank-west source at rim(k)")
    patch = receiver(script, k)
    return Row(patch+"0"*(2*t-8)+row.data, 7-t-len(patch), "10", row.right)


def layout(inputs, script, k=0, *, east="0"):
    if len(inputs) != 5 or set(inputs)-{"0", "1"}:
        raise ValueError("expected five binary inputs in B G H D L order")
    return mount(Row("10"+inputs+"10", rim(k), "0", east), script, k)


def replay(inputs, script, k=0, *, east="0", extra=0, flip=None, backend="auto"):
    return contact.replay(layout(inputs, script, k, east=east), script,
                          time=date(k), extra=extra, flip=flip, backend=backend)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("inputs", help="five literal bits in B G H D L order")
    cli.add_argument("--flight", type=int, default=0)
    cli.add_argument("--change", type=int, help="flip the generated sign at this tick")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--east", default="0")
    command = cli.add_mutually_exclusive_group(required=True)
    command.add_argument("--script", help="H hold, F flip, 0 or 1 write, R read")
    command.add_argument("--subtract", type=int, nargs=3, metavar=("WIDTH", "A", "B"),
                         help="subtract B and the generated bit from A, then READ")
    args = cli.parse_args()
    program = (args.script if args.subtract is None else
               write.block(*args.subtract, subtract=True)+"R")
    print("departure site", rim(args.flight), "arrival", date(args.flight))
    edit = None if args.change is None else (args.change, sign_site(args.flight, args.change))
    print(replay(args.inputs, program, args.flight, east=args.east, extra=args.extra, flip=edit))
