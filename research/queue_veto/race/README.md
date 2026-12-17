# A one-site race for a generated pair

From tick zero, read **site 17** at every tick. Whichever word
appears first in its temporal trace decides the outcome.

| Word | Decision |
|---|---|
| `00010001000` | Accept. The tag machine halts. |
| `00010001001` | Reject forever. The tag machine runs forever. |

This [13-state detector](../../../Rule30/QueueVetoRaceMonitor.lean) stores
the length of the matched prefix, from zero to ten, or one of two
absorbing decisions. It needs no clock, appointment, timeout or
moving observer. It sends nothing to the cellular automaton.

[Lean](../../../Rule30/QueueVetoRaceResult.lean) proves exact equivalence with
exhaustion on the four programs below and checks the response to all
twelve additional diagnostic experiments. The [literal words](../../../Rule30/QueueVetoRaceWord.lean)
and the finite-state detector agree. Each program begins with tape
`1`. Its five appendants are `[ab, 1, 1, 001, 1]`.

| ab | First head at tick 16 | Second head tick | First word ends | Decision | Later accepting word ends |
|---|---:|---:|---:|---|---:|
| 00 | 0 | 32 | 603 | Accept | — |
| 01 | 0 | 32 | 801 | Reject | 1,757 |
| 10 | 1 | 64 | 339 | Reject | 2,192 |
| 11 | 1 | 64 | 394 | Reject | 1,319 |

**The order matters.** Each of the three nonhalting inputs eventually
produces the bare accepting word. [Kernel checks](../../../Rule30/QueueVetoRaceAlias.lean)
establish the three later occurrences shown above. An observer that
keeps searching after rejection would make false reports.

## What supplies the two bits

From west to east, install the [Wicket](../../coupler/wicket/README.md) background
`bit(2 + x − 14)` on all x below 14. Write these 25 cells starting at
14, then zeros forever.

```text
0101 00101000000000 11ba111
```

[Only sites 35 and 34](../../../Rule30/QueueVetoRaceCode.lean) vary. They
hold program bits a and b respectively. The western tail has period
143. No single initial site equals the answer across the four jobs.
The common spacer was selected by searching this finite truth table.

Command 0 emits ab. The first generated head is at site 51, tick 16.
A high sends a `1` to the tail, changing the next read from
site 66 at tick 32 to site 98 at tick 64. Both appointments are
actual next-command times. The time changes with the first result.
The source [empties after three commands](../../../Rule30/QueueVetoRaceSource.lean)
on 00. The other tapes reach five-command cycles.

For the causal check, optionally invert the first head with flag i
and the second with flag j. Use the second position selected by
the **post-edit** first value. The moving [write masks and command
update](../../../Rule30/QueueVetoRaceModified.lean) on the physical trajectory
give the same choice. All 16 outcomes satisfy

```text
accept iff (a XOR i) = 0 and (b XOR j) = 0.
```

The comparison on the source side changes just those two heads
and leaves the program unchanged. Ordinary runs have no interventions.

## What is verified

* [Ranks](../../../Rule30/QueueVetoRaceRanks.lean) finds the rightmost moving
  discrepancy at each power of two. The western phase shift guarantees
  a discrepancy, and the eastern blank bounds its location.
* [Clock](../../../Rule30/QueueVetoRaceClock.lean) checks the compact reader
  against every live command of each unmodified orbit. It still
  carries an external extent and date for interpreting the source.
  The site-17 detector never consults it.
* [Scan](../../../Rule30/QueueVetoRaceScan.lean) and
  [Truth](../../../Rule30/QueueVetoRaceTruth.lean) evolve the packed light cone
  and the detector together through each first decision. The largest
  completion time in the checks is 823. The numbers are verification
  witnesses. The detector has no time parameter. Absorption proves the
  verdict for the whole infinite future.

The race removes the prepared sampling date in this finite example.
Its permanent rejection state is outside Rule 30. A general cyclic
tag machine need not produce any finite certificate of nonhalting.
This construction leaves open a compiler that handles unbounded
source tapes and keeps the race unresolved for arbitrarily long runs.

```sh
lake build Rule30.QueueVetoRaceResult
python3 -m research queue_veto_race
PYTHONPATH=. python3 tests/python/queue_veto/test_queue_veto_race.py
```
