# A second operation on the rounded count

The [controlled carry](CARRIER29_RIM_ADJUST.md) can pass the full rounded
count into another arithmetic stage. That stage reads the next digit,
updates the quotient and lets the resulting delay choose between two
independent words. Both updates and the assignment use a single Rule 30
orbit. The time at which the old marker arrives need never be supplied
to the next instruction.

## How the second carry works

Let `k` be an incoming count. The first operation rounds it up to even.
It sends the half-count `q = ceil(k/2)` onward as the number of extra
58-tick periods. Nine neutral slots give the active word enough length for
the next operation. No command depends on the incoming magnitude.

The next 498 sites can start in either of two phases `d`. Each 58-tick
period swaps those phases, so the arriving pulse meets phase
`e = d XOR (q mod 2)`. Its active transit then costs 437 ticks for
phase zero or 379 ticks for phase one. These times differ by exactly
one incoming period. The outgoing delay and marker bit satisfy

```
lag = floor(q/2) + (d AND (q mod 2))
2 × lag + e = q + d
```

Increasing `q` by two always adds a full 116 ticks. The marker says
whether the next digit is zero or one. Its first raw bit is the
complement of `e`. [Clock](../../../Rule30/LampStopCarrier29RimQuarterClock.lean)
proves the phase swap and [Run](../../../Rule30/LampStopCarrier29RimQuarterRun.lean)
proves the timing and digit equations. [Board](../../../Rule30/LampStopCarrier29RimQuarterBoard.lean)
proves the whole signal for arbitrary incoming counts and arbitrary western
continuations. On the entry row the second operation's phase choice affects
only those 498 sites.

## The next decision

A further 328-site receiver takes either active word on time, or a full
uninterrupted period if the lowest possible arrival date passes. It
generates a high control bit exactly when `lag > 0`. Thus phase zero
selects on `k ≥ 3`, phase one on `k ≥ 1`. A high bit selects the first
of two equal-length words. The next register contains twice the chosen
tally plus one, ready for [another operation](CARRIER29_RIM_RETURN.md).

| k | q | Phase zero (lag, e) | Phase one (lag, e) |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0, 0 | 0, 1 |
| 1 or 2 | 1 | 0, 1 | 1, 0 |
| 3 or 4 | 2 | 1, 0 | 1, 1 |
| 5 or 6 | 3 | 1, 1 | 2, 0 |
| 7 or 8 | 4 | 2, 0 | 2, 1 |

For a register ready at ray `n`, the following ages are relative to entry.
Ray `j` is site `t−j` at tick `t`. Write `B = 6980−58d` and let `L` be the
length of each fresh word.

| Event | Age | Ray |
| --- | ---: | ---: |
| First corrected departure | 6543 + 58q | n + 9219 |
| Second corrected departure | B + 116 × lag | n + 9717 |
| Decision cell | B + 112 | n + 9860 |
| Sign enters the bank | B + 248 | n + 10045 |
| Fresh tally ready | B + 880 + 2839L | n + 10959 + 3918L |

The decision can occur before either corrected departure. For example,
if `k = 27` and `d = 0` it occurs at age 7092, followed by the two
departures at ages 7355 and 7792. A full period of the idle signal is
itself enough to steer the choice.

[Bank](../../../Rule30/LampStopCarrier29RimQuarterBank.lean) proves both
arithmetic outputs and the new register on that one orbit.
[Edit](../../../Rule30/LampStopCarrier29RimQuarterEdit.lean) proves that
flipping the decision cell alone selects the opposite bank.

## Replay

```sh
python -m research.general.lamp_stop.carrier29_rim_quarter 11 0 111,000
python -m research.general.lamp_stop.carrier29_rim_quarter 111 0 111,000
python -m research.general.lamp_stop.carrier29_rim_quarter 111 0 111,000 --edit
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_quarter
```

The first two commands assign zero and three respectively. The third
reports the same corrected half, lag and digit as the second, then changes
the one control cell. The assignment changes from three to zero.

The replay inspects moving rays. The bank choice happens inside Rule 30.
The initial row prepares later instructions through known idle histories.
The two digit stages have different clock periods, and the assignment
keeps only a threshold decision in its new register. Arbitrarily many
non-destructive digit operations and an autonomous halt remain open.

[A three-bit accumulator](CARRIER29_RIM_REGISTER.md) takes the full
lag as increments, combines the terminal digits with its stored value,
and passes the computed high bit to repeated physical writes.
