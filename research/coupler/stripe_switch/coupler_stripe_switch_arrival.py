"""One fixed station reads a winning command, applies it and writes a control bit."""

from argparse import ArgumentParser

from research.coupler.stripe_switch.coupler_stripe_switch import BASE, boundary
from research.coupler.stripe_switch.coupler_stripe_switch_triple import NAMES, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Index 2*sender + operand. Each entry is exactly 249 cells, low bit first.
# The first number is the shift relative to the slot's usual start at 140.
PACKETS = (
    (0, 0x3ff0496b2217fea086434c2fdde3c59d600ff5a811c76),
    (280, 0x3d8bcc775cbf61a28d6ec87eff45e8e6ef6f6d9880db086),
    (280, 0x3d8bcc775cbf61a28d6ecbc4ff45e8e6c4cf6d9880db086),
    (0, 0x3ff0496b2217fea086434e2fdde3c59d400ff5a811c76),
    (280, 0x3d8bcc775d0261a28d6ec87eff45e8e6c4cf6d9880db086),
    (0, 0x3ff0496b2317fea086434c2fdde3c59d400ff5a811c76),
    (0, 0x3ff0496b2217fea086434c2fdde3c59d400ff5a811c76),
    (280, 0x3d8bcc775cbf61a28d6ec87eff45e8e6c4cf6d9880db086),
)
LETTERS = ("0000000000110", "1001011000110", "1010000000101", "0011000110110",
           "0100001001010", "0101011001000", "1110001000011", "1111000011000")


def cells(word):
    return format(word, "0249b")[::-1]


def check_packets(backend="python"):
    """Independent reconstruction of the fixed alphabet, not needed when placing packets."""
    for index, (shift, word) in enumerate(PACKETS):
        lane, q = divmod(index, 2)
        bits = tuple(int(j == 2*lane+1) for j in range(6))
        time = 4 if shift else 0
        _, (data,) = sample(seed(bits), [(time, 140-time, 249)], backend)
        if data != cells(word) or shift != 280*((lane >> 1) ^ (lane & 1) ^ q):
            raise AssertionError("incorrect packet")
        if LETTERS[index][1:4] != format(index, "03b"):
            raise AssertionError("incorrect command and operand")


def sheet(slots):
    """Place each packet separately in its own 980-cell block."""
    if any(j < 0 or not 0 <= index < 8 for j, index in slots.items()):
        raise ValueError("expected nonnegative slots and packet numbers in range(8)")
    data = list(BASE*(1+max(slots, default=-1)))
    for j, index in slots.items():
        shift, word = PACKETS[index]
        start = 980*j+140+shift
        data[start:start+249] = cells(word)
    return Row("".join(data), left=boundary(-1, -1), right=BASE)


def race(counts, data):
    if len(counts) != 4 or min(counts) < 0 or len(data) != 4 or set(data)-{0, 1}:
        raise ValueError("expected four nonnegative counts and four operand bits")
    return {4*n+i: 2*i+q for i, (n, q) in enumerate(zip(counts, data))}


def first(frames):
    """Only the thirteen fixed sites and the next two rows enter the receiver."""
    for t, frame in enumerate(frames):
        if frame not in LETTERS:
            continue
        if t+2 >= len(frames):
            raise ValueError("missing output samples")
        u, v, q = map(int, frame[1:4])
        out = int(frames[t+1][2])
        second = int(frames[t+2][3])
        if out != u ^ (v | q) or second != u:
            raise AssertionError(("wrong fixed-site output", t))
        return t, 2*u+v, q, out, second
    return None


def replay(slots, backend="auto"):
    # The bound only sizes the finite replay. It is independent of the winning packet.
    stop = 980*(max(slots, default=0)+1)
    engine, frames = sample(sheet(slots), [(t, -324, 13) for t in range(stop+1)], backend)
    report = first(frames)
    if not slots:
        if report is not None:
            raise AssertionError("idle hit")
        return engine, None
    j = min(slots)
    index = slots[j]
    date = 980*j+604+PACKETS[index][0]
    lane, q = divmod(index, 2)
    if not report or report[:3] != (date, lane, q) or frames[date] != LETTERS[index]:
        raise AssertionError(("wrong arrival", j, index, report))
    return engine, report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, default=[2, 3, 1, 1])
    parser.add_argument("--data", default="0110")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, result = replay(race(args.counts, tuple(map(int, args.data))), args.backend)
    t, p, q, answer, control = result
    print(f"{engine}  first hit at {t}  {NAMES[p]}({q})")
    print(f"site -322 at {t+1} gives {answer}")
    print(f"site -321 at {t+2} gives {control}")


if __name__ == "__main__":
    main()
