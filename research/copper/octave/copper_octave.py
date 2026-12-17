"""Finite checks for the phase-five switch. No giant Rule 30 patches."""
from research.copper.chant.copper_chant import age, latch, signals
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import binary


def word(fillers, b):
    """All but one of the first bits of the five tiles are low."""
    if len(fillers) != 5 or b not in (0, 1):
        raise ValueError("expected five tiles and a bit")
    r = len(fillers[0])+1
    if r & (r-1) or any(len(t) != r-1 for t in fillers):
        raise ValueError("need one common power-of-two tile width")
    return "".join(m+binary(t) for m, t in zip("00"+str(b)+"00", fillers))


def check(fillers):
    """Replay all ordinary commands through the decision and later cycles."""
    program = latch("010").program
    r = len(fillers[0])+1
    pre = 200*(r-1)
    k = pre+109
    left, right = (encode(word(fillers, b)) for b in (0, 1))
    gap = 1 << (16*r+1)
    if age(0, right)-age(0, left) != gap:
        raise AssertionError("launch separation")
    low = (1116695691523 << k)-age(0, left)
    high = low+(2 << k)-gap
    for b, tape in enumerate((left, right)):
        s = list(program.states(tape, pre+600))
        if s[pre] != (0, encode("00"+str(b)+"00")):
            raise AssertionError("halving")
        phase, head = s[k]
        if phase != 5 or head[0] != str(b) or k <= len(tape):
            raise AssertionError("genuine generated head")
        if s[k+1] != (6, head[1:]+program.rules[5]*b):
            raise AssertionError("phase-five appendant")
        def date(i):
            return age(i, s[i][1])-age(0, tape)
        if not date(k) <= low <= high < date(k+1):
            raise AssertionError("overlap")
        if 130*high+201 >= date(k+1 if b else pre+200):
            raise AssertionError("receipt")
        marks = tuple(signals(w[0] for _, w in s))
        if b:
            if marks or s[pre] != s[pre+184]:
                raise AssertionError("quiet cycle")
            # Diagnostic source copy only. Omit one payload write.
            changed = list(program.states("0"+head[1:], 59, phase))
            if changed[-1] != (0, encode("0")):
                raise AssertionError("omission")
        elif s[pre+200] != (0, encode("0")) or marks[-5:] != tuple(
                range(pre+420, pre+601, 40)):
            raise AssertionError("singleton")
    return k


if __name__ == "__main__":
    for h in range(5):
        fill = ["0"*((1 << h)-1)]*5
        print("tile width", 1 << h, "decision", check(fill))
