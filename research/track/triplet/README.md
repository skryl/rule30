# Three high contacts for the repeating eight-rule interpreter

[Lean](../../../Rule30/TrackTripletResult.lean) verifies this test for a single
fixed [Latch](../../double_relay_bobbin_track/latch/README.md) table. Its input
encodes any two-counter program and both starting counters. The table
keeps running after the interpreted program halts.

1. Take the dates of **high** Walker samples, measured in ordinary Rule 30 ticks.
2. Listen to three **consecutive** such dates, a, b and c.
3. Report if (b − a) mod 35 is 32 and (c − b) mod 35 is 3.

Every report implies a halt. Conversely, a halting run supplies a complete
report after any chosen time, even if listening starts late. Any constant
delay cancels out. No low samples, command indices, gap sizes or source
states have to be transmitted.

**The remaining assumption matters.** Walker selects positions and dates
on the source orbit. The physical circuit below is proved conditional on
the right signals arriving. We have no general construction to deliver
them within an autonomous Rule 30 orbit. This is an external readout
theorem and a conditional physical alarm. Universality remains open.

## Why three dates suffice

At command i the reader sees a bit on the actual Queue orbit. Let D be
the time in panel units. Each unit is 2^(192|P| + 284) Rule 30 ticks,
congruent to 11 modulo 35. For consecutive high commands i and i + d the
[gap equation](../../../Rule30/TrackTripletWait.lean) gives

    D(i + d) − D(i) = s(d) · 8^i + W(i mod 8)   (mod 35)
    s(1) = 22
    s(d + 1) = s(d) + 24 · 8^d                  for d ≥ 1
    W = [8, 29, 27, 6, 8, x, 0, 0]

Only x depends on the program. A 32, 3 pair in ticks gives 22, 13
in panel units. Those numbers alone could describe other command
gaps. The [queue invariant](../../../Rule30/TrackTripletRange.lean) rules out
the aliases. In particular, all high spacings are between 6 and 16,
seven cannot end at command 3 modulo 4, and a 13 ending at command 2
modulo 4 cannot be followed by ten. The last assertion tracks the
boundary between appendants and remains valid across generations.

The [pair theorem](../../../Rule30/TrackTripletPair.lean) now forces d = 10
twice, for **every** x. Three high heads at i, i + 10 and i + 20
imply the source halt by Latch's existing correctness theorem.

## Fixed phases and a physical receiver

A second version sets the clock once. For the initial X-encoded tape v
use δ = 11 · (1 + Queue.body(v)) mod 35. After adding δ to every date
look for the three residues **26, 23, 26**. That implies the same gap
criterion. After a halt, the queue returns to its one-letter seed every
40 commands. At every return the first high has adjusted residue 26.
The next two highs give 23 and 26. Six consecutive high samples in
this terminal cycle always include a match, while five can miss it.

The [physical receiver](../../track_chime/trio/README.md) stores the
matched prefix, then latches. A block lasts 2,097,152 ticks. Each
block contains two possible contact slots. A zero input keeps the
state unchanged. A one causes the updates below.

| Block date modulo 35 | No match | Saw 26 | Saw 26,23 | Latched |
| --- | --- | --- | --- | --- |
| 26 | Saw 26 | Saw 26 | Latched | Latched |
| 23 | No match | Saw 26,23 | No match | Latched |
| Other | No match | No match | No match | Latched |

Walker dates are already multiples of this block length. Delay them
by (8δ mod 35) whole blocks, plus any constant number of 35-block
cycles. In slot m, at tick 1,048,576m + 12,572, a zero at site 160
requests the block value. At a request, the fixed Boolean function
of sites 162 through 164 must return one exactly for a delayed high.
Bypassed slots are unrestricted.

Under that [supply assumption](../../../Rule30/TrackTripletSupply.lean) and
the receiver's initial western program, Lean proves a stationary report
at site −884 occurs at some tick iff the two-counter program halts.
After a positive result the receiver repeats its report every 1,048,576
ticks. The soundness direction covers **every** tick.

## Reproduce the timing examples

```sh
lake build Rule30.TrackTripletSupply
python -m research track_triplet
python -m research track_triplet --start 201
python -m research track_triplet --word 00100
python -m unittest discover -s tests -p test_track_triplet.py
```

The small demonstration uses payload 010. Input 00000 produces reports
at commands 220, 260 and 300. Starting at 201 still catches 260 and 300.
Input 00100 gives no reports in the tested interval. These examples
replay the exact dates via integer arithmetic. The unbounded result
for compiled two-counter inputs comes from the Lean proof.
