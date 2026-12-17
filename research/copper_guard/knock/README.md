# Two stationary cells for a returning control

The [Guard compiler](../overview/README.md) sends the special packet
`1110` back to the head of the live queue. Each trial samples
**two adjacent physical sites**. Wait for the first high on the
right. Report if the left site is high on both subsequent ticks.
The detector receives no arrival time or parity.

Each trial is still started and positioned externally. The test
assumes a genuine packet launch and a pair near the midpoint of
its pulse flight. The location varies between trials. This does
not establish a fixed all-time halt detector.

## Which packet returns first?

If the first marked one is read at source step i, with v still
behind it, the flag reaches the front at packet ordinal
`M = i+1+length(v)`. Every previous packet trial rejects. The
first positive test uses the stored packet **at the head**, after
all earlier survivors have been processed. Further generations
double runs of consecutive controls and expose arbitrarily long
runs at arbitrarily late launches. See
[Burst](../../../Rule30/CopperGuardBurst.lean) and
[First](../../../Rule30/CopperGuardFirst.lean).

## How the pulse distinguishes the control

For a reference at the launch of packet m count later strobes
whose gap west of the source beats the reference gap. Use the
805th such strobe. The comparison with the 302nd winner alone
also gives the answer. The ranks below are offsets from j = 12m.

| Packet | 302nd winner | 805th winner |
| --- | ---: | ---: |
| Empty | 2 | 1 |
| 0010 | 10 | 1 |
| 0011 | 12 | 1 |
| 1110 | 1 | 12 |

[Ordinal](../../../Rule30/CopperGuardOrdinal.lean) verifies the comparison.
The 805th winning row is exactly `1609 × 2^j` strobes after the
launch. At that row the physical rank j+1 tap is low exactly for
the flag. The region strictly between this tap and the high source
is blank on all four branches.

Let D be the distance from this tap to the source and put the
left sensor C at the source minus `floor(D/2)`. Keep both C and
C+1 fixed from this row onward. The right sensor first rises at
`floor(D/2) − 1` ticks, following at least 6m quiet ticks on both
sites. For an even D the left sensor reads the complemented tap
one tick later. For an odd D it reads the complemented tap two
ticks later. On a flag the extra space behind the tap guarantees
two consecutive highs in either case.
[Knock](../../../Rule30/CopperGuardKnock.lean) and
[Receiver](../../../Rule30/CopperGuardReceiver.lean) prove the timing and
decision. [Intervention](../../../Rule30/CopperGuardIntervention.lean)
proves a single flip anywhere along the tested ray, from the
initial row through the decisive cell, vetoes the trial. This
diagnostic retains the same trial date and sites.

## Longer challenges

A challenge for n+1 consecutive flags waits the time that deleting
that fixed prefix without writes would require. Its verdict still
distinguishes a flag at the head, even if fewer flags are present.
A full run of n+1 flags reaches rank `j+12(n+1)`. This gives at
least `12n+11` rays of separation below the tested tap. In a
separate intervention the bit can be sent west at full speed
through the resulting blank interval. Every source that reaches a
mark admits these longer tests arbitrarily late.
[Challenge](../../../Rule30/CopperGuardChallenge.lean),
[Flight](../../../Rule30/CopperGuardFlight.lean) and
[Echo](../../../Rule30/CopperGuardEcho.lean) give the precise conditions.

## Replay

```sh
lake build Rule30.CopperGuardIntervention
python3 -m research copper_guard_knock
python3 -m unittest discover -s tests -p 'test_copper_guard*.py'
```

The compact panel with period 32 and seed `11` supplies both parities.
These are individual trials with chosen packet and address, independent
of the full program-header proof. The three pairs begin with the first
right high and are printed left to right.

| Address | Distance | Quiet ticks | Flag | Data or empty |
| ---: | ---: | ---: | --- | --- |
| 0 | 13 | 5 | 01 11 10 | 01 11 00 |
| 1 | 14 | 6 | 01 11 10 | 01 01 01 |

All ten sampled single-cell flips veto the flag. The tests include
the seed itself, before the chosen challenge row.
