# A positive pulse gap on one unedited orbit

The [pilot controller](../../../Rule30/TrackLyricGap.lean) always sends one
pulse. It then checks two ordinary Rule 30 cells once, stores the
answer and sends either an endless pulse train or nothing further.
The listener knows only a fixed local pattern and the gap 524,288.
It can start at any tick.

This works as a physical receiver. It has a precise limitation as
a detector of the [eight-rule latch](../sender/README.md). A short
experiment classifies 29 of the 32 five-letter inputs at command 200.
**An unbounded family of opposite outcomes has identical pulse times,
even if the listener can observe every pulse forever.**
The equality of pulse decisions on that family is a Lean theorem
independent of the finite computer replays.

## The observation

Use the [sparse pulse](../../../Rule30/TrackLyricGapSparse.lean) at site −881.
Test a candidate start t at the following nine offsets, then repeat
at the same offsets plus 113,211.

| Low | High |
| ---: | --- |
| 486 | 82, 587, 1092, 1597, 2102, 2607, 3112, 3617 |

This is an 18-bit comparison at one site. The full two-window test,
comparing two 4,096-bit words, is equivalent at **every** tick of this
installation. Neither comparison receives a phase input.
A positive report is a second pulse exactly 524,288 ticks after
the first. The all-start theorem excludes intervening pulses. Only
36 reads are needed to check a proposed report. Scanning all starts
takes ongoing observations.

In the positive case a report starts in any 524,288 consecutive
ticks. Its last read is 641,116 ticks after that start, hence at most
1,165,403 ticks after an arbitrary listening date. A report depends
only on matching bits. There is no missing-pulse timeout.

The starter packet at sites 0 through 7 is `01110010`. A tape u
occupies the literal eastern layout beginning at 8, with no work
suffix. The western prefix first uses Heartbeat hold, next uses
Paired enabled, then repeats Paired hold forever. Both sides have
fixed periodic tails for all u. The west is chosen before launch.
[Controller.serial](../../../Rule30/PentaTollEastStrikeGridStock.lean)
allows replay in slots by retaining the right half of the previous
result and installing exactly the corresponding precomputed west
within each next backward cone.

| Event | Time | Site |
| --- | ---: | ---: |
| Pilot starts | 70515 | −881 |
| Pilot confirmation starts | 183726 | −881 |
| Early pickup and neighbor | 593396 | 168, 169 |
| Late pickup | 593404 | 165 |
| Decision at the admission pin | 593844 | −8 |
| First possible repeat | 594803 | −881 |
| Its confirmation starts | 708014 | −881 |
| Next possible repeat | 1119091 | −881 |

Write T for the conjunction of an early high at 168 and a late low
at 165. The neighbor is recorded for diagnostics. The [all-tick
theorem](../../../Rule30/TrackLyricGap.lean) gives, without any empirical
assumption,

```
pulse(t)  ↔  ∃k, t = 524288·k + 70515  and  (k = 0 or T)
report(t) ↔  ∃k, t = 524288·k + 70515  and  T
```

## What the physical measurements establish

Use the editable latch payload `010`, expanding each letter to its
eight-bit Weave encoding. Feed the resulting tape directly to the
installation. The Rule 30 simulation never consults the cyclic tag
rules. The table below compares with a separate cyclic tag reference.
The comparison target here is **length 8 at command 200**.

| Input | Length | Sites 168,169,165 | First three pulses | Result at 200 |
| --- | ---: | --- | --- | --- |
| 00000 | 8 | 110 | 111 | hit |
| 00010 | 8 | 110 | 111 | hit |
| 01000 | 8 | 110 | 111 | hit |
| 01010 | 8 | 011 | 100 | miss |
| 11001 | 16 | 110 | 111 | early |
| 11101 | 64 | 110 | 111 | false forever |
| Other 26 inputs | greater than 8 | varies | 100 | correct silence after pilot |

All sixteen inputs with second letter 0 agree with the target.
[Scope.source](../../../Rule30/TrackLyricBurstScope.lean) checks the exact
source classification for all 32 inputs. The conjunction T was
measured separately on each of the 32 direct installations.
[Gap.sixteen](../../../Rule30/TrackLyricGapScope.lean) and
`Gap.indistinguishable` use those 32 finite results as the explicit
hypothesis `Gap.Replay`. Each simulation also checks the actual pin,
returned register and both complete vertical windows through the
first three slots. The infinite continuation and all intervening
ticks follow from the controller proof.

On `00000`, length 8 recurs at every command 200 + 40i. On `11101`,
the queue length is always at least 23. Assuming the measured T,
**the binary pulse histories of those two inputs agree at all times**.
`Gap.coins` includes each fixed realization of any external random
bits used by the reader. Under the same random seed distribution,
the output laws coincide. Assigning equal prior mass to these two
inputs forces error 1/2 for any always-answering binary listener.
Repeated listening to this stream cannot reduce that error. This
statement concerns pulse decisions. Other cells and unclassified
bits of the raw column can differ.

## An unbounded family and an irrelevant letter

Take D = 2^H for any H ≥ 15. Start from `00000` or `00100`, replacing
every letter by itself followed by D−1 zeros. Change the second
letter to either d = 0 or d = 1. Both resulting tapes have 40D
encoded bits. In the [Lean indexing](../../../Rule30/TrackLyricScramble.lean),
H = h+1. The first halving sweep throws away d. At command
200(D−1) the phase and tape are exactly those of the original
five-letter input.

* The expanded `00000` reaches length 8 at every 200D + 40i.
* The expanded `00100` always stays at length at least 12.

For each d, the two words share their first 38,000 letters. The
decisive rightmost site is 593,404 + 165 = 593,569, strictly before
12 + 16·38,000. Therefore [Gap.both](../../../Rule30/TrackLyricGapLift.lean)
proves identical pulse histories in each pair **without** a replay
assumption. At H = 15 there are already 1,310,720 tape bits, with
the positive recurrence beginning at command 6,553,600.

Two actual prefix replays suffice to name the schedules. These are
the only observations assumed by `Gap.Seen`.

| Discarded letter d | Prefix | Contacts | Both source outcomes |
| ---: | --- | --- | --- |
| 0 | 38,000 zeros | 110 | pulse in every slot |
| 1 | 01 and 37,998 zeros | 011 | isolated pilot |

The bare classifier can be wrong indefinitely in either direction.
A stronger detector needs a later transfer of queue information,
or an installation that brings the relevant data into this cone.

## The complementary heartbeat experiment

[Heartbeat](../../../Rule30/PentaTollEastStrikeGridHeartbeat.lean) runs a
different western program. When monitored at slots congruent to 5
modulo 14, the first qualifying pair stops the pulses. On this board
[Interrupt.time](../../../Rule30/TrackLyricInterrupt.lean) identifies the final
pulse by a positive match of its two words and one high 524,774 ticks
later at the same site. That marker is unique. A late listener can
miss it. The periodic pulse train here describes the recognized
word times, with no periodicity assertion about the entire column.

In [Burst](../../../Rule30/TrackLyricBurst.lean) only slot 1 listens. Both
`00000` and `11101` then produce pulse train `100` over the first
three slots, with marker start 70,515 and extra high 595,289. All 32
heartbeat trials have the same recorded contacts as the positive
trials, viewed on their respective installations. The two tables
are independent finite observations. Short unrelated patches
`0000011` and `0100011` also give different stop decisions in the
three-slot heartbeat control.

[Delivery](../../../Rule30/TrackLyricDelivery.lean) isolates a sufficient
condition for actual communication from the raw queue. In the
representation `0b 0b … 1 000…`, cell 16 is high exactly at length 8
and cell 17 then reads low. Present these cells at sites 168 and 169
at offset 69,108 in an armed slot. The physical circuit forces
the later low at 165, so that occurrence is recognized. The
`Feeds` hypothesis allows idle slots and unbounded waits. It requires
truthful presentations before the first stop and enough visits to
each command residue modulo 40. Autonomous transport of those
two cells is open. The finite five-letter hits, with raw 110,
do not establish this 10 presentation.

[Dense](../../../Rule30/TrackLyricDense.lean) and
[Rhythm](../../../Rule30/TrackLyricRhythm.lean) give two limits on other
heartbeat proposals. A fixed word of length L recurring with every
start gap at most g, where 2g ≤ L+1, forces a fixed raw period
away from any allowed grace windows. This conflicts with the
existing left-edge exclusions for the Queue controls. The active
western supply here is outside those assumptions. Also, a live
refresh strictly tied to sparse real command dates can leave gaps
from s through 2s+C for any fixed C, defeating even a timeout as
long as elapsed time plus C.

## Reproduce

```sh
make orbit_fast preload_fast
python -m unittest discover -s tests -p test_track_lyric_sender.py
python -m research track_lyric_burst --positive --common --all
python -m research track_lyric_burst --all
```

The first long command checks the two large common prefixes and the
32 direct trials. The second checks the 32 complementary trials.
Without `--all`, the eight words of form a0b0c give a shorter check.
The numeric columns after each five-letter word are the independent
source length, backend name, contacts and three pulse decisions.
