"""Recover the four input masks from a short converter and an intermediate target."""
from research.track.kiln.track_kiln import MASKS, SHORT, encode

# Common 55-bit region immediately to the west of the X output at tick 30.
BRIDGE = "1001011111101000110111101001011010000100010000011001000"
# Western part of the final 52-bit cone at tick 59, indexed by erase / keep.
GUARDS = ("100100101011000000000010", "000000100100011110010111")


def evolve(s, ticks):
    """Visible output of the finite cone, beginning at the old origin + ticks."""
    if len(s) <= 2*ticks:
        raise ValueError("cone too short")
    x = int(s[::-1], 2)
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return f"{x:0{len(s)}b}"[::-1][:len(s)-2*ticks]


def prepend(s, ticks, target):
    """Recover one input cell at a time from east to west by left permutivity."""
    for bit in reversed(target):
        low = evolve("0"+s, ticks)[0]
        s = str(int(bit != low))+s
    return s


def active(b, keep):
    start = SHORT[0]+encode(b)+"0000010000000000"+"0"*23
    # The 30-tick output supplies the X record and its local eastern context.
    after = evolve(start, 30)
    mid = prepend(BRIDGE+after, 29, GUARDS[keep])
    seed = prepend(start, 30, mid[:79])
    if evolve(seed, 30) != mid:
        raise AssertionError("wrong second generation")
    return seed


def derive():
    masks = []
    for phase in range(4):
        prefix = active("0", phase == 2)[:79]
        if phase == 1:
            prefix = "0"*40+prefix[40:]
        elif phase == 3:
            prefix = prefix[:61]+str(1-int(prefix[61]))+prefix[62:]
        mask = prefix+SHORT[phase % 2]+"0"*8+"0000010000000000"+"0"*23
        if phase % 2 == 0:
            for b in "01":
                selected = mask[:123]+encode(b)+mask[131:]
                if selected != active(b, phase == 2):
                    raise AssertionError("a control depends on the input")
        masks.append(int(mask[::-1], 2))
    return tuple(masks)


if __name__ == "__main__":
    actual = derive()
    if actual != MASKS:
        raise AssertionError((actual, MASKS))
    print(*(hex(m) for m in actual), sep="\n")
