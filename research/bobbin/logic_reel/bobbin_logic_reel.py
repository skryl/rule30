"""Regenerate two counters in the five-rule queue, then branch on the new sum."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import encode, step


def digits(text):
    return tuple(map(int, text))


PATH = digits("401414")
OTHER = digits("414401")
WEST = digits(
    "0230211323402403402404410101343011212412412002334323213233410401212323"
    "433121230231313233431230112211240404040140123232003401304010444102312121"
)
EAST = digits(
    "344433012101230123120134030040404023112323012301232323012303412402244342433340"
    "404023340240240403340403400130112412230233413434402403400101013412402301010103440"
)
SPLIT = digits("44300013211141300013014042103002000400300013")
SPLIT_EXIT = digits("44001213400002322014314142312043121000103310")
JOIN = digits("443000132111413000130020314314310043024130104140")
JOIN_EXIT = digits("440012134000023220143042201143440034114023031121")
MASKS = tuple(map(digits, (
    "0332204", "422", "1334331", "12214000",
    "234331", "230331", "3233012", "00124",
    "04331", "00330", "00331", "00014",
    "233012", "31330014", "331330124", "0004",
    "3422", "11030", "1330331", "230124",
    "230330", "230014", "331330014", "23004",
    "03012", "1330124", "1330014", "133004",
    "31330124", "3133004", "33133004", "",
)))


class Replay(NamedTuple):
    input_bits: int
    branch_command: int
    selected_phase: int
    empty: bool
    branch_word: tuple
    final_highs: int


def pair(left, right):
    if left < 0 or right < 0:
        raise ValueError("expected nonnegative operands")
    return (1,) * left + WEST + (2,) * right + EAST


def steer(word):
    """The prefix whose next sweep writes word and leaves phase zero."""
    p, body = 4, ()
    for d in word:
        body += (3,) * ((d - 1 - p) % 5) + (2,)
        p = (d - 1) % 5
    return body + (3,) * (-p % 5)


def branch(rounds, mask):
    """Both surrounding words are independent of the operands."""
    if rounds < 0 or not 0 <= mask < 32:
        raise ValueError("expected nonnegative rounds and a five-bit mask")
    incoming = PATH * rounds + JOIN + (2,)
    leaving = PATH * rounds + JOIN_EXIT + (2,)
    steady = (4,) * len(incoming)
    return convert(steady, incoming, steer(MASKS[mask])), convert(leaving, steady, ())


def replay(rounds, mask, left, right, erase=None):
    """Run literal binary commands from installation to the branch and beyond.

    The subsidiary phase calculations only check the raw binary states.
    They never change the binary tape or supply individual writes. In the
    optional diagnostic one generated high is cleared at a completed round.
    """
    if erase is not None and not 1 <= erase <= rounds:
        raise ValueError("the diagnostic requires a completed round")
    west, east = branch(rounds, mask)
    tape = encode(west + pair(left, right) + east)
    size = len(tape)
    time = 0
    for _ in range(2):
        time, tape = step(time, tape)
    for k in range(rounds + 1):
        expected = west + pair(left + 3*k, right + 3*k) + east
        if scan(time, tape) != State(4, expected):
            raise AssertionError(f"wrong pair at round {k}")
        if k == erase:
            offset = len(west) + left + 3*k - 1
            site = next(i for j, i in enumerate(i for i, b in enumerate(tape) if b == "1")
                        if j == offset)
            if (time+site) % 5 != 1:
                raise AssertionError("wrong intervention phase")
            tape = tape[:site] + "0" + tape[site+1:]
            left -= 1
            if scan(time, tape) != State(4, west + pair(left + 3*k, right + 3*k) + east):
                raise AssertionError("the edit changed another high")
        if k < rounds:
            for _ in PATH:
                time, tape = step(time, tape)
            west = drive((4,)*6, west)[1]
            east = drive(PATH, east)[1]

    for _ in range(49):
        time, tape = step(time, tape)
    total = left + right + 6*rounds + 2
    if scan(time, tape) != State(4, steer(MASKS[mask]) + (3,)*total):
        raise AssertionError("wrong merged counter")
    time, tape = step(time, tape)
    branch_time = time
    q, word = scan(time, tape)
    if (q, word) != (total % 5, MASKS[mask]):
        raise AssertionError("wrong physical phase or branch word")
    for _ in range(6):
        time, tape = step(time, tape)
    state = scan(time, tape)
    if (mask >> q) & 1:
        if state.ones:
            raise AssertionError("positive branch still has a high")
        # One final sweep consumes any trailing zeros.
        time, tape = step(time, tape)
        if tape:
            raise AssertionError("did not exhaust")
    else:
        if state.write != 4 or 3 in state.ones or not set(state.ones) - {1}:
            raise AssertionError("missing growth seed")
        for _ in range(3):
            time, tape = step(time, tape)
        if len(scan(time, tape).ones) != 2*len(state.ones) - state.ones.count(1):
            raise AssertionError("wrong three-sweep increase")
    return Replay(size, branch_time, q, not tape, word, len(state.ones))


def predicates():
    """Recover the 32 masks directly from the FIFO operations."""
    for word in MASKS:
        value = 0
        for p in range(5):
            state = State(p, word)
            for _ in range(6):
                state = send(*state)
            if not state.ones:
                value |= 1 << p
            elif state.write != 4 or 3 in state.ones or not set(state.ones) - {1}:
                raise AssertionError("unresolved branch")
        yield value


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--left", type=int, default=1)
    parser.add_argument("--right", type=int, default=2)
    parser.add_argument("--mask", type=int, default=2,
                        help="empty iff bit at the residue of the combined count is one")
    parser.add_argument("--erase", type=int,
                        help="clear the last new left pulse after this completed round")
    args = parser.parse_args()
    print(replay(args.rounds, args.mask, args.left, args.right, args.erase))


if __name__ == "__main__":
    main()
