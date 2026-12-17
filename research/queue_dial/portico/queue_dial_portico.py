"""A first-return guard read every ordinary tick from a genuine moving launch."""
from research.compass_queue.overview.compass_queue import launch
from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.general.rule30.rule30 import Program


def run(value, t):
    for _ in range(t):
        value = step(value)
    return value


def rail(row, half):
    """Find the exact western end and verify the complete moving suffix period."""
    width = 64
    while True:
        origin = step(int(cone(row, -width, len(row.data))[::-1], 2))
        turn = run(origin, half)
        if turn != origin:
            j = (turn ^ origin).bit_length()-1
            word = origin >> j
            if run(turn >> j, half) != word:
                raise AssertionError("missed a full period")
            return j-width, word
        width *= 2


def listen(value, reference):
    """The comparison omits bit zero. Only a match authorizes reading it."""
    t = 0
    while (value ^ reference) >> 1:
        t += 1
        value = step(value)
    return t, int(value == reference)


def replay(program, w, n=0, reduced=None, backend="auto"):
    row = initial(program, w)
    tape = w
    for j in range(n):
        tape = tape[1:]+(program.rules[j % len(program.rules)] if tape[0] == "1" else "")
    p = 1 << (len(row.data)-2)
    level = 3*n+3*(len(w)+max(map(len, program.rules))*3*n)+8
    if reduced is not None:
        level = reduced
    k = 1 << (level+3*n)
    a = launch(3*n, tape)
    if not tape or a >= k:
        raise ValueError("need a live tape within the guard scale")
    start = 1+p*(a+1001*(a << level))
    half = 2*p*k
    key, reference = rail(row, half)
    # Remove only complete periods of the verified suffix from tick one onward.
    t = 1+(start-1) % (2*half)
    opening = run(reference, t-1)
    delay, hot = listen(opening, reference)
    if (delay, hot) != (p*(k-a), int(tape[0])):
        raise AssertionError("wrong initial return")
    if listen(opening ^ 1, reference) != (delay, 1-hot):
        raise AssertionError("wrong opening veto")
    width = len(row.data)-key
    window = [(t+delay, t+delay+key, width)]
    mode, (normal,) = sample(row, window, backend)
    _, (flipped,) = sample(row, window, mode, flip=(t, t+key))
    expected = f"{reference:0{width}b}"[::-1]
    if normal[1:] != expected[1:] or flipped[1:] != expected[1:] or normal == flipped:
        raise AssertionError("incorrect literal guard")
    if int(normal == expected) != hot:
        raise AssertionError("wrong native result")
    return mode, start, key, delay, hot


if __name__ == "__main__":
    for word in ("0", "1"):
        print(word, *replay(Program(("",)), word))
    for bit in ("0", "1"):
        print("reduced", *replay(Program((bit,)), "1", n=1, reduced=4))
