"""Sum of pairwise products selecting a physical two-bit instruction."""
from argparse import ArgumentParser

from research.general.lamp_stop import carrier29_rim_duet_feedback as feedback
from research.general.lamp_stop import carrier29_rim_duet_runner as runner
from research.general.rule30.rule30 import binary


def literals(left, right, *, terminal=False):
    if len(binary(left)) != len(binary(right)):
        raise ValueError("the product needs equal length operands")
    suffix = "+0" if terminal else "0"
    return "".join(a+"1"+b+suffix for a, b in zip(left, right, strict=True))


def read(bits, left, right, commands, backend="auto"):
    """Keep the old population. Visit index 2*population + product sum."""
    data = literals(left, right)
    commands = tuple(commands)
    if len(commands) <= 2*len(bits)+len(left):
        raise ValueError("one command is needed for every possible index")
    prefix = ("00",)*len(left)
    extra = 2*len(bits)+len(data)+2-len(prefix)-len(commands)
    out = runner.observe(bits, 0, data, 0, prefix+commands+("00",)*extra, backend)
    index = out.index-len(prefix)
    if index != 2*bits.count("1")+sum(a == b == "1" for a, b in zip(left, right, strict=True)):
        raise AssertionError(out)
    return out._replace(index=index)


def test(left, right, threshold, *, alarm=False, backend="auto"):
    """Charge only on each product and apply a physical guard to the total."""
    data = literals(left, right, terminal=True)
    blocks = feedback.Block(1, data), feedback.Block(threshold, "1+")
    out = feedback.observe("", blocks, alarm=alarm, backend=backend)
    total = sum(a == b == "1" for a, b in zip(left, right, strict=True))
    if out.counts != (0, total, int(total < threshold)):
        raise AssertionError(out)
    return out


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("commands", nargs="*")
    p.add_argument("--bits", default="")
    p.add_argument("--threshold", type=int, choices=(1, 2), default=1)
    p.add_argument("--alarm", action="store_true")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    if a.commands:
        if a.alarm:
            p.error("the alarm belongs to the threshold version")
        print(read(a.bits, a.left, a.right, a.commands, a.backend))
    else:
        if a.bits:
            p.error("the population input belongs to the table version")
        print(test(a.left, a.right, a.threshold, alarm=a.alarm, backend=a.backend))


if __name__ == "__main__":
    main()
