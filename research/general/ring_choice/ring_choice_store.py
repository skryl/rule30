"""Read independently installed words, holds and erasures on one Rule 30 orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass
from research.general.ring_choice.ring_choice import Schedule, search
from research.general.ring_scan.ring_scan import bits, direct, pack, scan


def guard(n):
    """A fixed word that resets n inverse carries, including unknown inputs."""
    if n < 0:
        raise ValueError("Negative depth")
    core = pack((j+n) % 2 for j in range(5*n))
    return bits(direct(core, 7*n+2, n) >> (2*n), 5*n+2)


@dataclass(frozen=True)
class Store:
    schedule: Schedule

    @property
    def fence(self):
        return 5*self.schedule.lags[0]+2

    @property
    def offset(self):
        return self.fence+self.schedule.spacing+self.schedule.ray

    @property
    def pitch(self):
        # The proof uses a looser bound. Any larger period multiple works.
        period = self.schedule.spacing
        return (self.offset // period + 1)*period

    def port(self, i):
        return i*self.pitch+self.offset

    def marker(self, i, word):
        if len(word) != len(self.schedule.lags) or set(word)-{'0', '1'}:
            raise ValueError("Wrong word for this schedule")
        return i*self.pitch+self.fence+self.schedule.spacing-self.schedule.cells[int(word, 2)]

    def install(self, commands):
        """Ray zero first. A dot leaves the field blank. A dash omits only the marker."""
        stop = guard(self.schedule.lags[0])
        raw = [0]*(len(commands)*self.pitch)
        for i, word in enumerate(commands):
            if word != '.':
                start = i*self.pitch
                raw[start:start+self.fence] = stop
                if word != '-':
                    raw[self.marker(i, word)] = 1
        return tuple(raw)

    def aperture(self, count):
        if count < 1:
            raise ValueError("Need at least one output")
        return self.port(count-1)+1

    def sample(self, raw, count, d=None):
        """Uses only the installed raw bits. Samples times 2^d - lag in one orbit."""
        width = self.aperture(count)
        if d is not None and d < width:
            raise ValueError("Insufficient return exponent")
        state = tuple(raw[:width])+(0,)*max(0, width-len(raw))
        if any(x not in (0, 1) for x in state):
            raise ValueError("Nonbinary cell")
        ports = [self.port(j) for j in range(count)]
        results = ['']*count
        for h in range(1, self.schedule.lags[0]+1):
            state, _ = scan(state)
            if h in self.schedule.lags:
                results = [str(state[r])+w for r, w in zip(ports, results)]
        return tuple(results)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('commands', nargs='+', help='binary writes, . to retain, - to erase')
    p.add_argument('--depth', type=int, default=66)
    p.add_argument('--extra', type=int, default=2, help='extra observations past the program')
    a = p.parse_args()
    first = next((w for w in a.commands if w not in ('.', '-')), '')
    if not first or len(first) > a.depth or a.extra < 0:
        p.error("Include a write, at least its length in scans and nonnegative extra count")
    s = search(len(first), a.depth)
    if s is None:
        p.error("No schedule found in this finite scan range")
    f = Store(s)
    try:
        raw = f.install(a.commands)
    except ValueError as e:
        p.error(str(e))
    count = len(a.commands)+a.extra
    print("Offsets before 2^d", *s.lags)
    print("Field width", f.pitch, "guard", f.fence, "use d at least", f.aperture(count))
    print("  Ray  Command  Reading")
    for j, out in enumerate(f.sample(raw, count)):
        cmd = a.commands[j] if j < len(a.commands) else '(tail)'
        print(f"{f.port(j):5}  {cmd:>7}  {out}")


if __name__ == '__main__':
    main()
