# Two countdowns, one three-state program

The [twelve-cell countdown](../../watch/far/README.md) can feed the
[three-state register](../packets/README.md) directly. Two input lengths meet
at the same place and time. The program and its stationary receiver
are identical, cell for cell, for either length, all sixteen Boolean
gates, all four input assignments and any finite extra payload.

## Try the two paths

```sh
python3 -m research counted
python3 -m research counted --inputs 10
python3 -m research counted --route long --change 2
python3 -m research counted 12 --gate 0x8 --ops swap12 merge --accept 0 1
```

In the first example the two operands are 1 and 1. XOR gives zero.
The two lengths encode different starting states for the same program.

| Observation | Short route | Long route |
|---|---:|---:|
| Twelve-cell blocks | 23 | 73 |
| Start of the connector | Site 1069 | Site 417 |
| First computed bit at tick 60 | 0 at site 1413 | 0 at site 1361 |
| Register first available | State 0 at tick 252 | State 2 at tick 684 |
| Register at site 1101, tick 684 | 0 | 2 |
| State at site 1, tick 2844 | 0 | 1 |
| First occurrence of 00101011 at sites −6 to 1 | Never | Tick 2865 |

The short route uses the intervening time for two swaps that cancel.
On the long route the detector repeats every 17 ticks after the first
hit. Try changing just one operand. A true XOR initializes state 1 on
both routes and this program rejects it. In the third command a
diagnostic copy inverts the carried zero at tick 120 and site 1337.
That single change sends the long route to state 1 as well.

## What moves

Write bits from smaller to larger sites. Immediately to the right
of the packets place `BBAAB` followed by one zero, an 89-cell
connector. The two [wire tiles](wire.py) have lengths 14 and 20.
Follow it with copies of `000100111110`, then an odd payload with two
independent operand cells at offsets 8 and 9. A four-bit instruction
selects the truth table. Its layout is independent of the operands.

Every 60 ticks the connector advances 60 sites to the right, passing
five blocks. The leading end of the payload advances 24 sites left
through two blocks. Seven blocks disappear between the two fronts.
The first two crossings compute the gate. After that the carried bit
flips on each crossing, so two crossings preserve it. At each 60-tick
checkpoint the entire train of future instructions is intact.

The last two or three blocks control the conversion to a physical
16-cell register. Two blocks take 72 ticks. Three take 84. All three
possible next commands work in either case.

| Input length | Gate gives 0 | Gate gives 1 |
|---|---:|---:|
| Short | 0 | 1 |
| Long | 2 | 1 |

For distance `n ≥ 0` the short route has `7(n+1)+2` blocks, the long
one `7(n+8)+3`. The extra seven steps and twelve ticks take
`7 × 60 + 12 = 432` ticks. Each swap takes 216. The short route also
starts 652 sites farther right, exactly two packets of 326 cells.
The two routes therefore meet at tick `60n+564`.

## What happens next

All 27 functions from three states to three states can be programmed
with at most five packets each. The compiler appends a classifier for
the desired acceptance set, followed by enough pairs of cancelling
swaps to keep the detector clear during transport. Those pairs depend
on the distance and program length alone. If the common program has
`m` packets, the shared register starts at site `1+110m`. Each command
moves it 110 sites left. Let `d = 60n+564+216m`.

The only detector is the [stationary receiver](../trit_latch/README.md).
The pattern appears exactly at ticks `d+21+17k` with `k ≥ 0` for an
accepting computation. For any rejection the detector stays silent
at every tick. All examples use a period-816 left tail and a blank
right tail. The receiver and the packet stream are loaded at tick
zero. Nobody inserts a register or corrects the orbit during the run.

## Proofs and limits

- [Cell certificates](../../../Rule30/CountedCells.lean) and
  [transport](../../../Rule30/CountedWire.lean) cover arbitrary continuations
  and any number of transfers.
- [The program](../../../Rule30/CountedProgram.lean) takes the first result
  from literal input cells. [Arrival](../../../Rule30/CountedArrival.lean)
  and [the finite patch](../../../Rule30/CountedPatch.lean) include the wait.
- [Timing](../../../Rule30/CountedBalance.lean) and
  [the complete machine](../../../Rule30/CountedMachine.lean) prove the common
  program, intermediate states and the exact detector schedule.
- [Changing the carried cell](../../../Rule30/CountedEdit.lean) and
  [following it to the detector](../../../Rule30/CountedProbe.lean) allow any
  positive number of earlier and later 60-tick steps. The changed
  register takes the other branch of the table. Whether that changes
  the eventual verdict depends on the program.
- [Independent replay](counted.py) checks the cells of the actual orbit
  against the table. [Tests](../../../tests/python/general/test_counted.py) exercise all 16
  gates, all 27 state maps, both routes and single-cell comparisons.

Distance here is stored in physical blocks that the computation consumes.
The supplied count and instruction list are finite. Learning how to
rebuild a count from the result and re-enter a program on the same
orbit is still an open step toward [universality](../../project/proof_plan/README.md).
