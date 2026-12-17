# Repeating the two live transfers

[LiveCycle](../../../Rule30/DoubleLiveCycle.lean) realizes a seven-label
two-counter program on one uninterrupted Rule 30 orbit. Every input
`(i, j)` starts at `drain` with `X = i`, `Y = j`. A fixed 67-cell
word is watched at every tick. If the first return ends in the odd
label the same transfers repeat forever, with fresh physical zero
tests on each pass.

| Label | Positive register or unconditional instruction | Zero case |
| --- | --- | --- |
| drain | Decrement X and go to addY | Go to back0 |
| addY | Increment Y and go to drain | |
| back0 | Decrement Y and go to addX0 | Stop |
| addX0 | Increment X and go to back1 | |
| back1 | Decrement Y and go to addX1 | Go to drain |
| addX1 | Increment X and go to back0 | |
| stop | Halt | |

`simulation`, `valid` and `correct` give the instruction simulation and
halting equivalence in the repository's `Two.Realizes` interface.
`even` classifies the halting inputs as those with even sum. The
machine conserves the total including a unit in flight at an increment.
It admits arbitrarily large initial registers and executes arbitrarily
many nontrivial transfer loops. For each fixed input the total stays
bounded. This is one program, with no claim of universality.

## First two transfers and the decision

Let `n = i+j` and `D = 64*(2*i+j+2)+59`. The nonpositive half uses
the two raw bead trains of [LiveTransfer](../live_transfer/README.md).
Writing the trains needs fixed blocks per unit and no parity test.
The positive half carries the moving continuation on every input.
The two exteriors are the alternating pattern and blank.

* Four stationary taps at 0, −66, −67 and −95 supply the label.
  Site −121 supplies the conditional test. `Front.cropped` in
  [DoubleLiveCycleRead](../../../Rule30/DoubleLiveCycleRead.lean) reads both
  registers from one current snapshot of radius `64*n+120` given
  the mass. This requires neither the initial split nor the elapsed time.
* At tick `D-57`, Y is empty and the label is back0 or back1.
  At tick `D`, the four taps distinguish stop from restart. The
  LiveTransfer tap pattern named `grow` means restart in this program.
  `fires` proves that the stationary word on sites −64 through 2
  occurs exactly at `D` on even inputs and never on odd inputs.
* [DoubleLiveCycleBranch](../../../Rule30/DoubleLiveCycleBranch.lean) proves
  `operand`, `terminal` and `choice`. The separate intervention
  `changed_bit` flips just site −121 at the last Y test. It reverses the
  observed enable condition 57 ticks later. The rightmost changed cell
  is −64. On an even input the detector hit disappears by `suppressed`.

There is an important causal limit. The restart selects a moving
window already evolving on both inputs. The stationary sensor cannot
write that window. The theorem `independent` proves the same moving
state survives the sensor intervention. The edited row need not itself
encode a valid input. The claimed simulation follows the unedited orbit.

## Repeated transfers on the moving window

The continuation uses the recurring window in
[CompassGrowthCounterStopGate](../../../Rule30/CompassGrowthCounterStopGate.lean).
Use `layout n` at index zero with period P, starting age S, direction
ray R and auxiliary ray A. These depend only on the mass. Set
`J = floor(D/P)` and prepare the positive half by applying the packed
Rule 30 moving-frame update

```
H(w) = w XOR ((w >> 1) OR (w >> 2))
```

to `2^(-A)` for `P*(4*J+3)+S-D` ticks. The low bit goes at site 1.
This aligns a single moving pulse with the end of the first return.
`waiting` and `launch` prove that the physical window reads
`(drain, n, 0)` at tick D. The compiler uses neither source execution
nor a list of future instructions. For executable Lean evaluation,
[fastEncoder_eq](../../../Rule30/DoubleLiveCycleFast.lean) identifies the packed
compiler with the abstract encoding. Its `HeadContact.fastDistance_eq`
computes train tap distances with clipped moving-frame words.

At tick t, relative site k of the moving window means physical site
`1-A+t+k`. The direction bit is at R. The bit at `R+2` is the
tested register's zero flag. The next moving direction cell holds
the XOR of those bits. An approaching pair of ones gives the register
split. `Ring.zero`, `Ring.live` and `Ring.tick` give the bit tests,
write, current registers and instruction delay. The projection
`cycling` in [DoubleLiveCycleProgram](../../../Rule30/DoubleLiveCycleProgram.lean)
maps these readings to the seven labels.

For every natural k on the continuing branch, `cycles` exhibits the
following states. `Ring.walk` accounts for each intermediate instruction.

| Tick | State |
| --- | --- |
| D + 4kP | drain, n, 0 |
| D + 4kP + 3P | back0, 0, n |
| D + 4(k+1)P | drain, n, 0 |

One complete return takes `4*n+2` ordinary counter instructions. For
example, input `(1, 2)` reaches its final stationary Y test at tick
386, restarts at 443, switches to back0 at 635 and restarts again
at 699. The period is 64 and the detector stays silent.

## Reproduction

```sh
lake build Rule30.DoubleLiveCycleRead Rule30.DoubleLiveCycleFast
python3 -m research double_live_cycle 1 2 --rounds 2 --backend python
python3 -m research double_live_cycle 2 2 --rounds 1
python3 -m unittest discover -s tests -p test_double_live_cycle.py
```

The replay captures both windows on one orbit, chooses the window
from the physical label, checks the source at each visit and checks
the stationary word continuously. The fixed tap column shows the raw
site −121 including the alternating Y polarity. The moving tap column
shows the raw zero flag. Both are relevant at test instructions.
The optional `--ticks` cap limits the observed horizon for large P.
Tests also compare Lean encoding residues, crop the first-phase
snapshots and perform the separate last-sensor intervention.

## Unaligned version with just one positive 1

[Relay](../../../Rule30/DoubleLiveCycleRelayRun.lean) gives a stronger input
and a shorter cycle for the same seven labels. The nonpositive half
is unchanged. The entire positive input is blank except for a 1 at
`1-R`. Its position depends only on the initial total. In particular
the encoder does not calculate the decision tick D. The moving
observer needs no auxiliary ray.

After the physical restart indication, check a finite word on
sites `t+1` through `t+1-R` at every tick t. The word is the
S-tick moving-frame image of the single 1, with its lowest bit
set. `Hot.acquire` proves that the first match arrives in fewer
than 2P ticks starting at any phase. The observer uses that first
match. The remainder of the source run is decoded from the
direction, distance to the first pair of ones and zero flag.
Each leg now takes P ticks. The final test of each leg takes
`P-2*n` ticks and every other instruction takes one.

The theorem `decision` identifies the physical branch on this
encoding. `acquire` and `recurring` prove the first launch, every
later X and Y launch and the recurring empty tests. `simulation`,
`valid` and `correct` are the corresponding instruction and halting
theorems, all in `Rule30.Two.LiveCycle.Relay`. The restart still
selects a separately evolving suffix. Within the suffix, the direction
write is causal. [redirect](../../../Rule30/DoubleLiveCycleRelayEdit.lean)
flips only the freshly written direction bit after a zero test.
The next launch executes a valid transfer in the opposite direction.
Both paths remain valid on every later leg and the stationary detector
stays silent. The intervention is a separate experiment.

For `(1, 2)`, restart is enabled at 443. The first launch word arrives
at 449. The zero test at 455 writes the direction used at 513 and
the next full cycle starts at 577. The program observer takes just
the row, total and sample horizon. In the replay the source and input
split are used separately for verification.

```sh
lake build Rule30.DoubleLiveCycleRelayRun
python3 -m research double_live_cycle_relay 1 2 --rounds 2 --backend python
python3 -m unittest discover -s tests -p test_double_live_cycle_relay.py
```
