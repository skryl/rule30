# Two writes to one moving register

One Rule 30 board takes two nonnegative numbers and **two instructions**.
The first operation writes a bit on a moving path. The second operation
takes that bit as its input 42 ticks later. Both preserve the five
neighboring address cells at their completion times.

The installer compiles the chosen pair into one 696-site field. The
first instruction has two choices, the second has ten. All 20 pairs
take exactly the same time. The instruction field is independent of both
operands. There is no need to know either operand to locate the two
results on the orbit.

## Example

Run an oddness test followed by an equality test.

```sh
python3 -m research.general.grid_revisit.grid_revisit_visit_duet 5 2 10 9
# avx512 first 1?1?1 ends at 518
# tick 528, site 522   1 | 10110
# tick 570, site 564   0 | 10110
```

The address is the sum modulo four. Here 5 + 2 gives address 3, or
11 in binary. The target starts low at tick 60. Mask 10 tests the
low address bit, so the first operation flips it high. Mask 9 tests
whether the two address bits agree. They do, so the second operation
flips the first result back to zero.

The same command with `--trial` inverts only site 522 just after
the first sample. The second operation now changes zero to one.
The initial row and the five address cells stay the same.
This diagnostic edit is separate from ordinary execution.

## What the two instructions compute

Let i be the eastern count, a the western count and r = (i + a) mod 4.
Number mask bits from zero, least significant first. The raw six-site
window runs from x = t − 6 through x = t − 1, with the target v first.

| Tick | Target | Address |
|---|---|---|
| 12i | v | r |
| 12i + 468 | w = v XOR first[r] | r |
| 12i + 510 | z = w XOR second[r] | r |

The first mask can be 1 or 10. The second can be 1, 3, 4, 6, 9, 11,
12, 13, 14 or 15. See the [truth tables](VISIT_COMMAND.md) for their
meanings. The alphabet of address codes here uses the alternate stored
bit, so its five-bit strings differ from [the single write](VISIT_WRITE.md).

## Finding the results from the row

Starting at tick zero, watch the single cell at x = t on every tick t.
Find the first five-tick window with a high on its first, third and
last ticks. The other two cells can have either value. Read the target
ten and 52 ticks after the last high. This detector moves right by one
site per tick. It signals a finite operation that always completes.
It does not recognize the halt of an unbounded computation.

[Lean checks the clock](../../../Rule30/GridRevisitVisitDuetClock.lean).
Until the new high the line shows a subset of a fixed 12-tick rhythm.
That rhythm never gives three highs spaced two ticks apart.
[The first match](../../../Rule30/GridRevisitVisitDuetSignal.lean) ends
at tick 12i + 458 for every supported pair. The
[replay](grid_revisit_visit_duet.py) supplies a simulation limit and
searches every tick up to that limit.

## How independent are the two choices?

The [path certificates](../../../Rule30/GridRevisitVisitDuetRoutes.lean)
verify a common record width and 37 or 38 full clock periods followed by
a short signal. That signal is split at the first write.
[The transfer theorem](../../../Rule30/GridRevisitVisitDuetRun.lean)
works for any compatible western data and either original target value.
Changing just the second choice leaves **the entire western field** at
the first write unchanged, as [proved on ordinary cells](../../../Rule30/GridRevisitVisitDuetBoard.lean).
[Replacing only the first result](../../../Rule30/GridRevisitVisitDuetReread.lean)
with either value makes the second instruction act on that value.

Both masks are chosen before execution. These particular operations
are conditional XORs on the same target, so their net effect can also
be expressed by one mask. The extra fact here is the separately
observable and usable intermediate state. For indefinite execution on
a fixed schedule see [recurring carry](VISIT_CYCLE.md).
