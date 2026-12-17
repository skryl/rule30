"""Replay the fixed five-rule counter test on the literal binary tape."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import encode, step

ROUTES = {
    # Sweep phases at the operand, denominator and output scale.
    "twice": ("2244441444444444444414", 1, 2),
    "thrice": ("32444442444104413441023444444431430224", 1, 3),
    "push": ("344444443434442302224234444444444414", 1, 5),
    "pop": ("32444440041400122411441344444444334", 5, 1),
    "clear": ("3444444434344423022242344444444444134", 1, 0),
}

# The phase adapters and the independent instruction slots from Scale.Short.
FRONT = (
    "211233103124003110312411223103114220033101011002123142112224233103310311143110"
    "211042202202220134221100100100022001144420000141000243411222431144423112201222"
    "0233143422003102411121411"
)
BACK = (
    "102003141141141141123414420310331041100214310223102200044211422200222001120122"
    "012200222012201000111101331103134101141014104122444123114114112202034410020011"
    "403110200222134114100010"
)
LETTERS = (
    "100331003134243103310031331101101100020021021134003312223121231100334312112113"
    "311340223311034233134133134421100331133340110031022334112233101114033103121103"
    "110102003110331002002022100313311014102102110331003133110033100311343102100110"
    "110033100312133"
)
TAIL = (
    "311033123123310331331331331112112312334022100021213311011011011334023311423140"
    "102343423311003413311423312110031333341031011422020100331033433434403313313343"
    "123123310331331103311233123113313311033101"
)
SLOTS = (
    (
        "100040022312221231334344203314422003143143142110314134424201001431041020422141"
        "022331401400203412134412202220043440410413311411411214102000104"
    ),
    (
        "000311343400331141031412312221201224213420220002211021031200042331411434341000"
        "202223100020233424112411411401223120031134344211204334412202220043440410413311"
        "411411214102000104"
    ),
    (
        "100040022111141141034141410112343100200014202331141121443101121122212310220310"
        "002042331103141012412034434200310103314144134113423340042412411002141201140003"
        "143421011000022102203103334112312200202001201220222004344041041331141141121410"
        "2000104"
    ),
    (
        "102020314112411410311002220412110143102110022140001110022003311002411411410200"
        "310434143410233400041034134424201001431041020422141022331401400203412134412202"
        "220043440410413311411411214102000104"
    ),
    (
        "100040022111141141034141410112343100200014202331141121443100223310020200142022"
        "000211343414120020111011031222112334420001143403431222101134310033103141123122"
        "0020200120414122004243101403311411214102000104"
    ),
)
LAYOUT = tuple(map(int, FRONT+"".join(SLOTS[int(i)] for i in LETTERS)+BACK))
RING = tuple(map(int, "2302300213413312012"))


class Result(NamedTuple):
    cells: int
    choice: int
    phase: int
    gate: int
    end: int
    write: int
    units: int
    empty: bool


def operand(name, n):
    """A local arithmetic check, feeding phases only in this auxiliary test."""
    if n < 0:
        raise ValueError("expected nonnegative n")
    phases, d, f = ROUTES[name]
    u = (4,)*(d*n)
    for p in map(int, phases):
        q, u = send(p, u)
        if p != q:
            raise AssertionError("phase change")
    if u != (4,)*(f*n):
        raise AssertionError("scale")
    return u


def run(k, *, edit=False):
    """No stage-by-stage steering. Read the generated command tape at each cut."""
    if k < 0 or (edit and k != 0):
        raise ValueError("use k >= 0 and edit only on the zero branch")
    n = 2*5**k
    t, tape = 0, encode(LAYOUT+(4,)*n)
    cells = len(tape)
    for j in range(38):
        if j == 2 and scan(t, tape) != State(4, LAYOUT+(4,)*n):
            raise AssertionError("installation")
        if j == 12:
            choice = t
            if t % 5 != (0 if k else 2):
                raise AssertionError("generated phase")
        if j == 16:
            gate = t
            if k:
                if scan(t, tape) != State(0, tuple(map(int, TAIL))+RING*(n//5)):
                    raise AssertionError("selected continuation")
            else:
                if scan(t, tape) != State(3, (3, 3)):
                    raise AssertionError("generated pair")
                if edit:
                    # The low immediately before the second high has phase two.
                    at = tape.rindex("1")-1
                    if tape[at] != "0" or (t+at) % 5 != 2:
                        raise AssertionError("wrong intervention")
                    tape = tape[:at]+"1"+tape[at+1:]
        if j == 37 or not tape:
            break
        t, tape = step(t, tape)
    state = scan(t, tape)
    target = (State(4, (4,)*(n//5)) if k else
              State(0, (0,)) if edit else State(0, ()))
    if state != target or bool(tape) != bool(k or edit):
        raise AssertionError("final queue")
    return Result(cells, choice, choice % 5, gate, t, state.write,
                  state.ones.count(4), not tape)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    print(run(args.k, edit=args.edit))
