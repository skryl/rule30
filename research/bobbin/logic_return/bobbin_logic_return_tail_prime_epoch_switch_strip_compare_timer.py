"""An autonomously reloaded short comparison and the adjacent controlled write."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Timer:
    program: int
    zero: int
    hold: int
    target: int

    def word(self):
        return binary(f"{self.target}{self.program}1{self.zero}00001{self.hold}00111100001")

    @property
    def answer(self):
        return self.program ^ self.zero

    @property
    def flag(self):
        return 1 ^ self.zero ^ self.hold

    def advance(self):
        if self.hold:
            return self
        return Timer(self.answer, self.flag, 0, self.target ^ (1-self.answer))


def layout(state, payload):
    return Row(train.register(1, 0) + binary(payload) + state.word(), left="1000")


def replay(state, payload, rounds=4, backend="auto"):
    """Compare the complete frame, both feedback rays and each physical gate."""
    if rounds < 0:
        raise ValueError("negative round count")
    row = layout(state, payload)
    events, visits = [], []
    body = row.data
    for m in range(rounds+1):
        t, i = 256*m, 12 + len(payload) + 256*m

        def need(age, offset, value):
            events.append((t+age, i+offset, str(value)))

        if body[:11] != train.register(1, 0) or body[-21:] != state.word():
            raise AssertionError(("return", m))
        if len(body) != len(row.data) + 384*m:
            raise AssertionError(("storage growth", m))
        events.append((t, -128*m-8, "00010001" + body + "000"))
        visits.append((t, state))
        if m == rounds:
            break
        r, s, b = state.zero, state.program, state.target
        a, d, nxt = state.answer, state.flag, state.advance()
        for j, bit in enumerate((r, 0, a)):
            need(2+j, 4, bit)
        if not r:
            for j, bit in enumerate((1, 0, 1-s)):
                need(10+j, 12, bit)
        release = 9 if r else 17
        need(release, release, f"{s ^ (1-d)}{d}{d}")
        need(9, 11, d)
        need(17, 19, d)
        need(19, 19, nxt.program)
        if not state.hold:
            gate = 16 if r else 18
            need(gate, gate-1, f"{b}{1-a}01")
            need(gate+1, gate, f"{nxt.target}{a}")
        for _ in range(32):
            body = train.send(body)
        state = nxt
    events.sort(key=lambda event: event[0])
    windows = [(t, i, len(w)) for t, i, w in events]
    engine, actual = sample(row, windows, backend)
    for (t, i, wanted), got in zip(events, actual, strict=True):
        if got != wanted:
            raise AssertionError(("physical mismatch", t, i, wanted[:32], got[:32]))
    return engine, visits, body[11:-21]


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rounds", nargs="?", type=int, default=8)
    parser.add_argument("--pins", default="0001", help="program, zero, hold, target")
    parser.add_argument("--payload", default="1001011")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(binary(args.pins)) != 4:
        parser.error("need exactly four pins")
    name, visits, storage = replay(Timer(*map(int, args.pins)), args.payload,
                                   args.rounds, args.backend)
    print(f"{name}  rounds={args.rounds}  storage={len(storage)}")
    for tick, state in visits:
        print(f"tick={tick}  S={state.program}  R={state.zero}  C={state.hold}  "
              f"B={state.target}  answer={state.answer}  delay={9 if state.zero else 17}")
