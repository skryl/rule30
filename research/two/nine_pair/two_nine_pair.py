"""Two live trits. Every instruction uses exactly 43 turns on the port layout."""

LABELS = (4, 6, 0, 5, 3, 1, 8, 2, 7)
WORDS = {
    "idle": ("1100010100100100100101000", "1100010100100100100101000"),
    "inc": ("0101001000010001010100011", "0100001001001010001101001"),
    "sub": ("00000000000011100001010001100", "110101100011001010101"),
    "dec": ("0130330001100200000200", "002020100111200012000"),
    "branch": ("33030030100000001311", "300000300130201000302"),
    "move": ("03020313010000010120", "10000310001000300330100"),
    "ifZero": ("0001100000100101010001110", "0100000110000101000110011"),
    "ifNonzero": ("1000100010000011001001011", "0100000101000010011001011"),
    "carry": ("030001302000012330000", "0300013300003131200"),
    "carryOne": ("033102000130030303", "0300110320200010023"),
    "swap": ("0000010100001000001000001000010", "0000010100001000001000001000010"),
    "packed": ("101000110111011100001", "0010000111010100010001010"),
    "fill": ("00212030200322020", "0030200230003022020"),
}
OPERATIONS = tuple(WORDS)


def keys(op, y=False):
    """The key sequence for the chosen operand (X by default)."""
    if op not in WORDS or y not in (False, True):
        raise ValueError("expected a supported operation and a binary operand selector")
    return tuple(map(int, WORDS[op][int(y)]))


def _update(op, a, b):
    if op == "idle":
        return a, b
    if op == "inc":
        return (a+1) % 3, b
    if op == "sub":
        return (a-1) % 3, b
    if op == "dec":
        return max(0, a-1), b
    if op == "branch":
        return max(0, a-1), (b+(a == 0)) % 3
    if op == "move":
        return max(0, a-1), (b+(a != 0)) % 3
    if op == "ifZero":
        return a, (b+(a == 0)) % 3
    if op == "ifNonzero":
        return a, (b+(a != 0)) % 3
    if op in ("carry", "carryOne"):
        v = a+b+(op == "carryOne")
        return v % 3, v//3
    if op == "swap":
        return b, a
    if op == "packed":
        return (a+1) % 3, (b+(a == 2)) % 3
    if op == "fill":
        return a, a
    raise ValueError("unsupported operation")


def step(op, y, xval, yval):
    """Arithmetic reference for testing. The installer never calls this."""
    if y not in (False, True) or xval not in range(3) or yval not in range(3):
        raise ValueError("expected a binary selector and two trits")
    if y:
        b, a = _update(op, yval, xval)
        return a, b
    return _update(op, xval, yval)
