# Two first-empty dates from one 16-cell sender

A single cyclic tag program **(0, 1, 01)** runs on inputs **a1b0**.
Two inputs run forever. Of the remaining two, one empties on command
11 and one on command 14. The first **1001 at site −3** ends exactly
when the corresponding display first becomes empty. All four rows use
the same timing, phase and padding. No edits occur on these orbits.

| Input | After four commands | +6 at tick 8 | +6 at tick 21 if still waiting | First 01 at 0, 1 | First 1001 at −3 |
| --- | --- | --- | --- | --- | --- |
| 0100 | 1 | High | High | Never | Never |
| 1100 | 01 | High | High | Never | Never |
| 0110 | 101 | Low | Already finished | 13 | 21 |
| 1110 | 0101 | High | Low | 26 | 34 |

The later branch makes a **second check of the same physical site**.
A high at the first check can mean either continuing forever or
waiting another lap. A stationary detector reading the last four
bits of site −3 distinguishes both arrivals from the two permanent
continuations without checking the date or reading the tape.

This example has four fixed-length inputs and at most five symbols
in flight. The second input bit b decides eventual emptiness.
The first bit a chooses the arrival time when b is high. This is a
bounded timing choice. Arbitrarily late decisions and a general
cyclic tag compiler remain open.

## Layout and writes

Use the phase-11 [Canal](../overview/README.md) field through site 0.
Place `0x8036 | ((1-a) << 11) | (b << 7)` at +1 through +16,
low bit first. The rest of the row is free. The program repeatedly
deletes its head and appends the next word of the three-word table
if the deleted bit was high. Stopping occurs when the tape empties.

The first four commands conditionally append 0, definitely append 1,
conditionally append 01 and drop a zero. The resulting tape consists
of the **new writes only**. At tick 4 the three physical entries are

* The optional 0 at +1, present if +8 is low.
* The unconditional 1 at +2.
* The optional pair at +3 and +4, present if +6 is low.

Site +8 held b initially. It has now been rewritten to the complement
of a. Site +6 holds the complement of b. On a separate copy, independently
reassign either or both occupancy indicators at tick 4. For all **16**
original and assigned pairs the complete tape agrees with the original
through command 3, then agrees with the newly selected input from
command 4 through the first empty tape or forever. This includes
changing a would-be early stop into a late one, a late one into
an early one, and exchanging either with an endless run.

The next command reads the generated front symbol. At tick 5 the
two possible added symbols use +9 and its complement, both gated
by +5, followed by +2. The table of later views in
[Setup](../../../Rule30/WatchHeadCanalMeterThirteenSplitSetup.lean) uses the
same convention of literal or complemented data and occupancy bits.
Command indices 0 through 10 have ticks
`0, 1, 2, 3, 4, 5, 13, 14, 16, 19, 20`. The [repeating views](../meter_thirteen_cycle/README.md)
begin at command 11 on tick 21, then ticks 26, 33 and 34.

The program on 1110 illustrates the full delayed path.

```text
1110 → 1100 → 1001 → 00101 → 0101 → 101 → 0101 → 101
     → 011 → 11 → 10 → 01 → 1 → 0 → ε
```

A separate single-cell test sets +6 low at tick 8. Every tested
assignment then produces the first 1001 at tick 21. The natural late
orbit uses no such test and sends the low on its own thirteen ticks later.

## Reproduction

```sh
python -m research watch_head_canal_meter_thirteen_split
python -m research watch_head_canal_meter_thirteen_split --data 01 --writes 11
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen_split.py
python -m research watch_head_canal_meter_thirteen_split --lean | diff - Rule30/WatchHeadCanalMeterThirteenSplitTable.lean
lake build Rule30.WatchHeadCanalMeterThirteenSplitResult
```

[Check](../../../Rule30/WatchHeadCanalMeterThirteenSplitCheck.lean) verifies
the finite prefix table with both fresh eastern bits at every step.
[Flow](../../../Rule30/WatchHeadCanalMeterThirteenSplitFlow.lean) checks the
generated write and the identity of the unedited path.
[Signal](../../../Rule30/WatchHeadCanalMeterThirteenSplitSignal.lean) proves
the two entry dates and the optional forced early contact.
[Live](../../../Rule30/WatchHeadCanalMeterThirteenSplitLive.lean) handles the
infinite continuations by induction. [Result](../../../Rule30/WatchHeadCanalMeterThirteenSplitResult.lean)
contains the ordinary and reassigned tape and alarm results.
