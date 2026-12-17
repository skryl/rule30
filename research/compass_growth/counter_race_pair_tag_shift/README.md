# A generated zero can change the fate of an unbounded run of pairs

A fixed station reads an ordinary cyclic tag computation that
appends **arbitrarily many pairs before reading the first generated
item**. Both branches consume their writes. One empties and one
continues forever. Nine stationary sites suffice for the command
clock, head and alarm, including the first tick. The detector alone
is the simultaneous six-site word **010000 at sites 6 through 11**.

On the live branch, a command reading the first generated one
writes a signal at site 11. Removing that one signal deletes the
pending generated zero, leaves all other sites unchanged, and
restores the *entire* terminating future. The delay to the first
alarm is unbounded. The ordinary computations use no interventions.

## Read the same nine cells every tick

Read words in increasing site order. The following tests start on
tick zero. They take no date, input or previous tape.

| Question | Raw test |
|---|---|
| First command of a pair | Sites 3 through 7 read 11001 or 01111 |
| Second command of a pair | Sites 3 through 7 read 00111 or 01000 |
| Head at a nonempty command | Complement of site 8 |
| Empty, checked on **every** tick | Sites 6 through 11 read 010000 |

Retain only the first alarm. All other ticks before it are idle
when neither command test succeeds. The command openings occur
at 11r and 11r+1, for r starting at zero. The proof covers every
intervening tick and the entire future of a continuing computation.
The raw head test is the same for all four program phases.

## The ordinary program

The table is **(10, 10, ε, 10)**. Each command consumes one bit,
appends its current entry only on one, and advances the phase.
Write B(n) = 13(n+1)−2 and let b = B(n). Start with **2b copies
of 10**, and optionally insert one zero after **2B(k) copies**
for any 0 ≤ k ≤ n. In particular k = n adds a trailing zero.

| Input | Outcome | First empty command index | First alarm tick |
|---|---|---:|---:|
| 2b copies of 10 | Halts | 8b | 44b |
| With one extra zero | Continues forever | Never | Never |

Each complete group of four commands on an unshifted run reads
1010, consuming two pairs and appending one. This also works
on the final pair. The new pair is then immediately consumed
by phases 2 and 3. The terminating run reads **2b original
pairs and 2b generated pairs** before emptying.

At the extra zero, let c = B(k) and a = 2b−c. The next tape
is a zero followed by a copies of 10. The command stream now
reads 0101 instead of 1010. Each high is on phase 1 or 3 and
writes another 10. Every two commands the tape returns with the
same a pairs and leading zero. The program phase advances by two.

The proof logs ordinary appendants separately. Through the last
original read, the pending tape equals the unused original suffix
followed by the complete log of writes. At command 4b on either
the unmarked input or the trailing-zero input, the log is
**b copies of 10**. Only the latter still has an original zero
before this log. The log and the replay's origin labels are
checks of FIFO order. Neither is supplied to Rule 30.

## A causal handoff

Let T = 22c. The second command of each pair also has a copy
of the complemented head at 10. On both compared orbits, site
11 is high at T+1. Thus Rule 30 writes the complement of 10 to
11 on the next tick. Independently setting site 10 to ¬v on
either row gives v at 11 on the next tick, for either bit v.

| Tick | Unmarked | With extra zero |
|---|---|---|
| T | Reads 1, appends 10 | Reads 0 |
| T+1 | Reads 0 | Reads 1, appends 10 |
| T+2 | Site 11 low | Site 11 high |
| T+11 | Reads 1 | Reads 0 |

At T+2 the **two whole rows differ only at site 11**. In the
source, the two queues at this handoff have a copies of 10, with
just one additional leading zero on the live branch. With k = n,
the read at T+1 on that branch is the first one written on tick
zero. The leading zero at the handoff is its partner from that
same write. Normally the next command reads it at T+11.

Lower site 11 at T+2 on a separate copy of the live trajectory.
Every subsequent row is now the terminating trajectory, with
the first alarm at 44b. For k = n that is **22b−2 ticks after
the edit**. Raising the same site on the terminating trajectory
gives the opposite switch and permanent silence. Both claims
include the entire history before the change. The input-wire
diagnostic at 10 above asserts only the value written at 11.

There are other opportunities on a **single** dying trajectory.
After any phase-0 write, raise only site 11 two ticks later,
at 22j+2 for any 0 ≤ j < 2b. The next command now reads a
zero before the remaining 2b−j pairs. All future heads follow
the shifted queue and the detector stays dark forever. There
are b such opportunities after all original items are consumed.

For n = 0, the unmarked input has 22 pairs. The first alarm
is at tick 484. With a trailing zero, the generated one is
read at 243 and the pending zero at 253. A change at 244
restores the first alarm at 484. On the unmarked input the
last opportunity to rescue it is tick 464.

## Installation and limits

Use the [Counter Race](../counter_race/README.md) fields.
For the eastern strip, count the original ones to obtain 2b
and use the standard incoming wave for amount 2(n+1).
On the west scan the original pairs to the first unexpected
zero. If present, install the western launch for amount k+1.
Otherwise leave the periodic medium unchanged. The western
launch needs no information about how many pairs follow
the zero. All nonnegative sites are independent of its presence
and position. All negative sites depend only on that position
or its absence.

Apply the same 97 local updates in the installer on every input.
Use a common interval at each n, a period-143 western exterior
and a blank eastern exterior. The proof preserves the input
split after preparation. In the unprepared coordinates the
first instruction occurs at tick 97. All dates above use
the prepared board, where it occurs at zero.

The eastern front is already installed at a distance set by
the original pair count. On a shifted input a protected
stationary boundary prevents that front from reporting.
This is a restricted simulation. The head sequence is periodic
on either side of the shift, and the extra zero's presence
already distinguishes the two outcomes. The long queue is a
run of identical pairs, with no independently variable payload
per pair. The proofs establish a stationary clock, command
heads, ordinary source transitions, a generated-item control
and exact empty timing. They do not establish storage and
rewriting of arbitrary tag words or universality.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftResult
python3 -m research compass_growth_counter_race_pair_tag_shift 0
python3 -m research compass_growth_counter_race_pair_tag_shift 0 --marker 0
python3 -m research compass_growth_counter_race_pair_tag_shift 0 --marker 0 --remove
python3 -m research compass_growth_counter_race_pair_tag_shift 0 --insert 21 --laps 100
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift.py'
```

The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagShiftResult.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Shift`.

| Theorems | Result |
|---|---|
| `independent`, `common`, `prepared_dry`, `prepared_wet` | Fixed preparation, common width and split fields |
| `dry_pulse`, `wet_pulse`, `add_pulse`, `remove_pulse` | Intrinsic two-command clock |
| `finite_command`, `extra_command`, `Command.check`, `At.advance` | Every ordinary pop, head, phase and first empty |
| `unshifted`, `shifted_run`, `result` | Simulation, exact timing and permanent silence |
| `fifo`, `collect`, `consumed`, `pending` | Provenance, read of the generated one and its write |
| `first_item`, `generated`, `controlled`, `later` | Input wire and two-way handoff |
| `rescue`, `continued`, `late_options` | Every phase-0 insertion and all later shifted heads |
