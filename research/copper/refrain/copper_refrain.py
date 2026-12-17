"""Full small moving-band replay of the independent tap corrections."""
from research.compass.tally.compass_tally import evolve
from research.copper.chant.copper_chant import age
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


def adjustments(pins):
    aligned = True
    out = []
    for j, pin in enumerate(pins):
        aligned = aligned and pin
        out.append((0 if aligned else 4 if pin else 2) << j)
    return tuple(out)


def replay(bias=36, *, native=False):
    """Take the two-rule 10 cycle through four generations from a real launch."""
    program = Program(("10", ""))
    word = "10"
    initial = age(0, word)
    size, stride = 96, 2
    seed = evolve(1 << (size-1), stride*(initial+bias))
    film = [seed]
    for _ in range(1 << 13):
        film.append(evolve(film[-1], stride))

    def tap(rank):
        return (film[1 << rank] ^ seed).bit_length()-1

    def reads(t, j):
        return (film[t] >> tap(j+1)) & 1

    refs = tuple(((1 << j)-initial) % (4 << j) for j in range(9))
    pins = tuple(reads(t, j) for j, t in enumerate(refs))
    slack = adjustments(pins)
    if slack[0] != 0:
        raise ValueError("expected a calibrated initial head")
    probes = set(refs)
    times, bits = [], []
    t = 0
    for j, (phase, v) in enumerate(program.states(word, 8)):
        if t != age(j, v)-initial+slack[j]:
            raise AssertionError("arrival time")
        probes.add(t)
        head = reads(t, j)
        times.append(t)
        bits.append(str(head))
        if bits[-1] != v[0]:
            raise AssertionError(("tap polarity", j))
        if j == 8:
            break
        out = program.rules[phase] if head else ""
        wait = ((1 if head else 3) << j)+((age(0, out)-5) << (j+len(v)))
        t += wait+slack[j+1]-slack[j]
    name = "integer"
    if native:
        row = Row(f"{seed:0{size}b}"[::-1], 1-size)
        ticks = sorted(probes)
        windows = [(i*stride, 1-size+i*stride, size) for i in ticks]
        name, data = sample(row, windows)
        if any(int(x[::-1], 2) != film[i] for i, x in zip(ticks, data)):
            raise AssertionError("native moving-band discrepancy")
    return name, "".join(bits), pins, slack, tuple(times)


if __name__ == "__main__":
    print(replay(native=True))
