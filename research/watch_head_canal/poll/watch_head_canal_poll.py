"""A three-cell vote in an otherwise undisturbed period-533 clock."""
from argparse import ArgumentParser

from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.meter_thirteen.watch_head_canal_meter_thirteen import inspect

SITES = (24, 30, 41)
LEFT = "".join(str(c >> 11 & 1) for c in COLUMNS)
RIGHT = LEFT[::-1]


def encode(bits):
    """Place the input verbatim as toggles. No vote or priority calculation."""
    binary(bits)
    patch = list(RIGHT * ((len(bits)+2)//3))
    for i, bit in enumerate(bits):
        n, lane = divmod(i, 3)
        j = 533*n+SITES[lane]-1
        patch[j] = str(int(patch[j]) ^ int(bit))
    return Row("".join(patch), 1, LEFT, RIGHT)


def expected(bits):
    """Independent prediction for the first 01 at the queue entrance."""
    binary(bits)
    for i in range(0, len(bits), 3):
        count = bits[i:i+3].count("1")
        if count:
            return 156+1677*(i//3) if count >= 2 else None
    return None


def replay(bits, through=None, backend="auto"):
    row = encode(bits)
    if through is None:
        through = 217+1677*max(0, (len(bits)-1)//3)
    result = inspect(row, through, backend)
    first = expected(bits)
    assert result.contact == (first if first is not None and first <= through else None)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="toggles in triples, nearest address first")
    parser.add_argument("--through", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    trace = replay(args.bits, args.through, args.backend)
    print(f"{trace.runner}  gate {trace.contact}  empty {trace.empty}  "
          f"00100 at −11 ends {trace.alarm}  00 at −26 ends {trace.remote}")
