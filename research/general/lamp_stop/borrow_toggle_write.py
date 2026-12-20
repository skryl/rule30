"""Load arbitrary unary actions and word arithmetic into a stationary Rule 30 register."""

from dataclasses import dataclass

from research.general.lamp_stop import borrow_toggle as toggle
from research.general.lamp_stop.borrow_toggle_read import PERIOD, SITE, WORD
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse

# Each entry is (effective 24-tick clock, next 24-site word). The four
# commands are prepared independently of each other and the live register.
ERASED = 0xabc6c8
ERASE_CLOCK = 0xeeeeeee3e3f8
RESET = (toggle.DECK[1][0], (0xfb00cceeeefb, ERASED))
COMMAND = {
    "H": toggle.DECK[0],
    "F": toggle.DECK[1],
    "0": RESET + ((ERASE_CLOCK, 0x9faaaa), (0xeeeeeeeeeeee, toggle.INITIAL[0])),
    "1": RESET + ((ERASE_CLOCK, 0x54c8d4), (0xcccccccccccc, toggle.INITIAL[1])),
}


def instructions(script):
    if set(script) - set("HF01R"):
        raise ValueError("expected H, F, 0, 1 or R")
    return "".join("FFH" if op == "R" else "H"+op+"H" for op in script)


def install(script, state=0, *, east="0"):
    """Exact closed board with 1,152 western cells for each 288-tick instruction."""
    if state not in (0, 1):
        raise ValueError("initial register must be a bit")
    data = ""
    for op in reversed(instructions(script)):
        for code, word in reversed(COMMAND[op]):
            # Align the alternating exterior by including one even site.
            target = "1"+data+toggle._bits(word)
            data = _inverse(target, 24, toggle._clock(code))[1:]
    return Row(data+toggle._bits(toggle.INITIAL[state]), -23-len(data),
               left="10", right=east)


def block(width, a, b, *, subtract=False, serial=False):
    """Digit pairs, encoded locally without computing any carries.

    serial=True exposes the two digits and the mode in separate commands.
    Its third instruction locally selects propagation or a new constant.
    """
    if width < 0 or min(a, b) < 0 or max(a, b) >= 1 << width:
        raise ValueError("expected unsigned words fitting the given width")
    if serial:
        def packet(x, y):
            gate = "F" if x ^ y ^ subtract else str(x)
            return "HF"[x]+"HF"[y]+gate+"HF"[subtract]
        return "".join(packet(a >> i & 1, b >> i & 1) for i in range(width))
    # Index 00,01,10,11. H propagates, 0 and 1 load fresh values.
    table = "H10H" if subtract else "0HH1"
    return "".join(table[2*(a >> i & 1)+(b >> i & 1)] for i in range(width))


@dataclass(frozen=True)
class Result:
    engine: str
    register: str
    reports: tuple[int, ...]
    reset: str
    data: str
    retained: str
    plus: str
    minus: str
    pins: str


def replay(script, state=0, *, extra=0, east="0", backend="auto", flip=None):
    """Observe physical command cells, local answer bits and every detector tick.

    plus and minus include an observation at each instruction, even if that
    instruction is outside an arithmetic block. The pins field gives site
    -10 at tick 142 of each instruction. On a flip this is the incoming bit.
    An optional diagnostic flip takes effect after the specified observation.
    """
    if extra < 0:
        raise ValueError("negative extra time")
    row = install(script, state, east=east)
    end = PERIOD*len(script)
    engine, words = sample(row, [(t, SITE, 1-SITE) for t in range(end+extra+1)],
                           backend, flip=flip)

    def raw(tick, site):
        return "".join(word[site-SITE] for word in words[tick:end:PERIOD])

    regs = raw(0, toggle.REGISTER)+words[end][toggle.REGISTER-SITE]
    hits = tuple(t for t, word in enumerate(words) if word.startswith(WORD))
    return Result(engine, regs, hits, raw(120, -33), raw(144, -25), raw(144, -10),
                  raw(128, -10), raw(127, -11), raw(142, -10))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--script", help="H hold, F flip, 0 or 1 write, R read")
    for option in ("--add", "--subtract"):
        mode.add_argument(option, nargs=3, type=int, metavar=("WIDTH", "A", "B"),
                          help="follow this arithmetic block with a READ")
    cli.add_argument("--serial", action="store_true", help="four instructions per digit")
    cli.add_argument("--state", choices=(0, 1), type=int, default=0)
    cli.add_argument("--east", default="0")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    program = args.script
    if program is None:
        program = block(*(args.add or args.subtract), subtract=bool(args.subtract), serial=args.serial)+"R"
    elif args.serial:
        cli.error("--serial requires --add or --subtract")
    out = replay(program, args.state, east=args.east, extra=args.extra, flip=args.flip)
    print(program)
    print(out)
    if args.script is None:
        if args.serial:
            bits = out.register[2:-1:4]
            print("Little-endian inputs", out.data[:-1:4], out.data[1:-1:4])
        else:
            bits = (out.minus if args.subtract else out.plus)[:-1]
        print("Little-endian output", bits, "=", int(bits[::-1] or "0", 2))
