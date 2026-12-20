"""Balanced three-mark expansion and an independently switched decoder."""
from argparse import ArgumentParser

from .bobbin_logic_return_fold import drive
from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_program import Compiler
from .bobbin_logic_return_tail_mirror_select import run

WRITE = '1423213122032003130140'
LEAVE = '1423214142042023101110'
QUIET = '4'*20 + '1'
LANE = ('0440000444444410', '1044444444332140')
TERMINAL = (
    "1113311123313313310223343111221111211101222213314033431123100023141334311012"
    "2224120031223103431000331100011033123104312111222331121234311331403133110033"
    "1410103133110200331103134402310100133141010313311031222111122331133334101010"
    "3133110003311331021002211110220031033334420311000133141010313311031202212111"
    "23311333341010103133110003311331021033343100100022223"
)


def data(word):
    if set(word) - set("01"):
        raise ValueError("binary input required")
    return word.replace("1", "2")


def layer(word):
    return "".join("022" if d == "0" else "220" for d in data(word))


def update(word, bit):
    if bit not in (0, 1):
        raise ValueError("one mode bit required")
    return "".join(str(int(d) ^ bit) for d in word)


def terminal(bit):
    path = LANE[bit]
    exit_path, tail = drive(path, TERMINAL)
    if exit_path != path[1:] + "0":
        raise AssertionError("wrong terminal exit")
    return tail


def install(word, bit):
    """Return the raw binary source, its start node and the mode position."""
    if bit not in (0, 1):
        raise ValueError("one mode bit required")
    c = Compiler()
    spacer = c.convert(LEAVE, WRITE, 0)
    field = c.pool.join(*(c.pool.pair(c.text(d), spacer) for d in data(word)))
    front = c.convert(WRITE, QUIET+"0", c.text(TERMINAL))
    post = c.convert(QUIET, WRITE[1:], 0)
    raw, _, fill = binary_encoder(c.pool)
    left = raw.join(fill(c.pool.pair(field, front)), raw.literal("0"))
    body = raw.chain((left, raw.literal(str(int(bit))+"000"), fill(post), raw.literal("0")))
    return raw, body, raw.length[left]


def replay(word, bit):
    raw, root, _ = install(word, bit)
    balanced = run(raw, root, 22)
    decoded = run(raw, root, 38)
    if balanced.state != (bit, tuple(map(int, layer(word)+TERMINAL))):
        raise AssertionError("wrong balanced checkpoint")
    if decoded.state != (0, tuple(map(int, data(update(word, bit))+terminal(bit)))):
        raise AssertionError("wrong decoded checkpoint")
    return balanced, decoded


def scripted(word, modes):
    """Exact clean delivery with one common frame per cell per supplied round."""
    data(modes)
    c = Compiler()
    frame = clock = 0
    for b in reversed(modes):
        lane = LANE[int(b)]
        wait = c.convert(lane, lane, frame) if frame else 0
        frame = c.convert(LEAVE, WRITE, wait)
        second = c.convert('0'+lane[:-1], lane, clock)
        clock = c.convert('0'+WRITE[:-1], WRITE, second)
    cells = tuple(c.pool.pair(c.text(d), frame) for d in data(word))
    raw, _, fill = binary_encoder(c.pool)
    return run(raw, fill(c.pool.join(clock, *cells)), 38*len(modes))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    args = parser.parse_args()
    for bit in range(2):
        a, b = replay(args.word, bit)
        print(f"Mode {bit} on {a.bits:,} raw bits reaches the same balanced "
              f"word after {a.commands:,} commands. After {b.commands:,}, "
              f"the data read {update(args.word, bit)} with "
              f"{len(terminal(bit))} following marks.")


if __name__ == "__main__":
    main()
