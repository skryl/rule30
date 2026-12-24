"""Two independent packets control a single write on an arbitrary raw register."""
from argparse import ArgumentParser
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

FIRST = "00001101111001101000010111010110"
SECOND = "00000110111100111110001000100001"


def position(width, index):
    """Western edge of a 32-cell block in the actual initial row."""
    return 4+12*(1 << width)*(index+1)


def seed(word, a=None, b=None):
    """The west is a literal word. The eastern blocks never overlap."""
    width = len(binary(word))
    if width < 2 or any(n is not None and n < 0 for n in (a, b)):
        raise ValueError("at least two bits and nonnegative addresses required")
    east = "1"
    for n, phase, data in ((a, 0, FIRST), (b, 1, SECOND)):
        if n is None:
            continue
        j = position(width, 2*n+phase)-10
        east = east.ljust(j+32, "0")
        if "1" in east[j:j+32]:
            raise AssertionError("packets overlap")
        east = east[:j]+data+east[j+32:]
    return Row(word+east, 10-width)


def read(traces):
    """Observe the signal and then read one whole register, with no date input."""
    it = iter(enumerate(traces))
    for t, view in it:
        if view[-1] == "1":
            try:
                _, output = next(it)
            except StopIteration as exc:
                raise ValueError("one more tick required") from exc
            return t, output[-2], output[:-2]
    return None


def expected(word, a, b):
    control, target = map(int, word[-1]+word[-2])
    return word[:-2]+str(target ^ (control & (a <= b)))+word[-1]


def replay(word, a, b, backend="auto", extra=0):
    """Check every tick through the answer on an unmodified physical row."""
    x = seed(word, a, b)
    w = len(word)
    stride = 6*(1 << w)
    end = stride*(min(2*a, 2*b+1)+1)
    windows = [(t, t+10-w, w+2) for t in range(end+2+extra)]
    engine, traces = sample(x, windows, backend)
    result = read(traces)
    answer = expected(word, a, b)
    if result != (end-1, str(int(a <= b)), answer):
        raise AssertionError(("first report", word, a, b, result))
    if any(v[-2:] != "10" for v in traces[:end-1]):
        raise AssertionError("early movement")
    if any(traces[j] != word+"10" for j in range(0, end, stride)):
        raise AssertionError("corrupted idle register")
    if traces[end-1][-2:] != str(int(a > b))+"1":
        raise AssertionError("wrong command")
    if traces[end] != answer+str(int(a <= b))*2:
        raise AssertionError("wrong controlled write")
    if w >= 4:
        u, v, written = map(int, answer[-4:-1])
        if int(traces[end+1][-6]) != u ^ (v | written):
            raise AssertionError("the second gate did not use the restored word")
    return engine, result, traces


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="10011001")
    p.add_argument("a", type=int, nargs="?", default=3)
    p.add_argument("b", type=int, nargs="?", default=5)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, (t, bit, data), traces = replay(args.word, args.a, args.b, args.backend)
    print(f"{engine}  first signal at tick {t}, site {t+11}")
    print(f"tick {t+1}  {args.a} <= {args.b} gives {bit}  {args.word} -> {data}")
    print(f"window before {traces[t]}, after {traces[t+1]}")


if __name__ == "__main__":
    main()
