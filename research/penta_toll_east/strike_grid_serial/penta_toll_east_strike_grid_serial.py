"""Finite transducers used by the Grid serial source and its literal-code tests."""

from research.penta_toll.station.penta_toll_station import PACKETS, bits
from research.general.rule30.rule30 import binary

STEP = 1_572_864
WIDTH = 56


def sweep(left, word):
    """The literal Window.pass for small west words, including the two zero pads."""
    binary(left+word)
    v = left+word+"00"*len(left)
    for _ in left:
        v = "".join(str(int(a) ^ (int(b) | int(c))) for a, b, c in zip(v, v[1:], v[2:]))
    return v


def ring(w=0x5557, n=16):
    """Periodic Rule 30 step by direct evaluation in little-endian order."""
    return sum((((w >> ((i-1) % n)) ^ ((w >> i) | (w >> ((i+1) % n)))) & 1) << i
               for i in range(n))


def letters(w):
    binary(w)
    return "".join("1"+b for b in w)


def mark(w):
    binary(w)
    return "111111"+w if w else ""


def packet(w):
    return bits(PACKETS[3+int(w[0])] if w else PACKETS[0], 8)


def initial(w):
    """Physical packet, literal tail and final high of Serial.Grid.initial."""
    binary(w)
    return packet(w or "0")+w[1:]+"1"


def mask(text):
    """Length-preserving involution, including its short final fragments."""
    binary(text)
    output = [text[:64]]
    for i in range(64, len(text), 16):
        s = text[i:i+16]
        if len(s) == 2:
            output.append(str(1-int(s[0]))+s[1])
        elif len(s) < 4:
            output.append(s)
        else:
            output.append("".join(str(int(b) ^ (1 if j == 1 else 0 if j == 3 else int(s[3])))
                                  for j, b in enumerate(s)))
    return "".join(output)


def stages(rules):
    """Conditional appends followed by one unconditional removal per rule."""
    if not rules:
        raise ValueError("empty rule table")
    for rule in rules:
        binary(rule)
    return "".join(rule+"-" for rule in rules)


def frame(w, q=0, history="1"):
    binary(w+history)
    if not 0 <= q < 2**WIDTH:
        raise ValueError("stage index out of range")
    return packet(w)+bits(q, WIDTH)+letters(w)+"0"+history


def parse(text):
    binary(text)
    if len(text) <= 64:
        raise ValueError("missing delimiter")
    q = int(text[8:64][::-1], 2)
    i = 64
    while i < len(text) and text[i] == "1":
        i += 2
    if i >= len(text):
        raise ValueError("missing delimiter")
    w = text[65:i:2]
    if packet(w) != text[:8]:
        raise ValueError("head and packet disagree")
    return w, q, text[i+1:]


def advance(ops, text, *, stride=STEP, masked=False):
    """One framed push or removal. Small even strides allow compact test histories."""
    if not ops or len(ops) > 2**WIDTH or set(ops)-{"0", "1", "-"}:
        raise ValueError("invalid stage table")
    if stride < 4 or stride % 2:
        raise ValueError("expected an even stride of at least four")
    w, q, history = parse(mask(text) if masked else text)
    if q >= len(ops):
        raise ValueError("stage outside table")
    op = ops[q]
    new = w[1:] if op == "-" else w+op if w.startswith("1") else w
    debit = stride+2*(len(w)-len(new))
    trace = ("1"+w[0] if w else "00")+"0"*(debit-2)
    result = frame(new, (q+1) % len(ops), trace+history)
    return mask(result) if masked else result
