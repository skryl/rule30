# One causal cell on the universal eight-phase queue

[Drop.detects](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropDecode.lean)
gives a single predetermined observation path and a single decision
algorithm for arbitrary two-counter programs. The path stays put or
moves **one cell east** on every tick. A listener may start at any
unknown tick c on this already running path. It receives one bit per
tick. No one supplies the program, input, tape width, queue state,
opening time or absolute clock.

For any fixed positive integer r, use the same r for placement and
reading on every input. For example, take r = 1. Let x be
`Drop.machine r p s` and let v be the consecutive bits at
`run x t (Drop.site t)` for t = c through c+n−1. Then

    (∃n, Drop.read r v = true) ↔ Halts (Two.step p) (Two.stopped p) s

Every report is sound. If the machine halts, all sufficiently long
recordings from c succeed. [Drop.receipt](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropDecode.lean)
proves that each report uses two **distinct raw highs** inside that
recording, both strictly after c, corresponding to the two authentic
terminal taps of the moving queue.

**Scope.** The observer can use unbounded memory, time and arithmetic.
It checks past measurements to reconstruct a schedule. The preparation
uses one extra universal compilation. The ordinary literal length then
determines the initial counter, and placement discloses this length.
The observer uses this information to reconstruct any missing eastern
rays by a finite simulation with simulated times strictly below c.
The eight-bit timing word occurs on all inputs. It is a clock, and
alone says nothing about halting. An autonomous physical halt signal
at a fixed location remains open.

There is also a [simpler variant](#glide-without-startup-simulation)
which avoids the extra compilation and the simulated rays. It has a
finite grace period for starting the listener.

All names below are relative to
`Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader`.

## The installation and its information content

Compile p,s once with the standard [universal interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean).
Write U for `Universal.number p s`. Give the resulting fixed program and
initial configuration ⟨entry,U,0⟩ to the ordinary
[Latch.Fixed](../../../Rule30/DoubleRelayBobbinTrackLatchFixed.lean) compiler.
The resulting eastern data are the literal [Cadence](../strike_grid_cadence/README.md)
payload. The west still runs the same seven-slot control.

Let E = 7 + payload length be the position of the last high before
translation. Move the whole board h = 8rE cells west. The translation
changes only the start of the finite patch in the encoding. Both
exterior periods remain fixed. Choosing r equal to the western period
length even preserves its global spatial phase.
[Drop.orbit and Drop.fixedWest](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropDecode.lean)
prove these claims about the actual Rule 30 row. No cells are edited
during the run.

[Drop.increasing](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropWidth.lean)
proves E strictly increases with U. The second compilation has level

    l = floor(log₂(7^A · 11^U)) + 3 · entry.val

where A is the fixed interpreter's table numeral. Its Latch word has
length

    (2^(l+1) + 2) · 3,518,437,343,100,928 + 4,194,304.

Incrementing U strictly increases l. The small change in alignment
padding cannot offset the resulting increase. Thus the observed
displacement identifies U by finite search. This is a real redundancy
in the setup. It also makes the input enormously larger than a direct
Latch.Fixed compilation. The proof needs no decision about halting
during preparation.

## A causal clock

Set log₂ 0 = 0 and round all logarithms down. For m ≥ 1 define

    B(m) = 16 · 4^m
    T(m) = B(m) + 2^floor(log₂ m) + 11.

At tick T(m) the path begins sampling relative ray −m, so the site is
t−m. Until T(1) it follows site t. Equivalently compute

    m = max(0, floor((floor(log₂ t)−4)/2))
    d = m−1 if m>0 and t<T(m), otherwise m
    x(t) = t−d.

The [address proof](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropPath.lean)
gives 0 ≤ x(t+1)−x(t) ≤ 1 at every tick. This is a fixed expression
in t using two logarithms. The recording can start long after the path
has started moving.

At each Cadence slot boundary, the western cells −76 through −1 in
station coordinates have the same contents. With the westernmost bit
in the low position the integer is 20241468566986483538029.
[Drop.real](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDrop.lean)
certifies these cells using the first four 19-bit commands 140453,
140453, 140453, 136046. Read the following eight cells relative to
that boundary.

| Slot-relative ticks t | Station-relative sites | Bits |
|---|---|---|
| 7 through 10 | t−69 | 1101 |
| 11 through 14 | t−70 | 1011 |

The word 11011011 contains the [forbidden straight diagonal](../../../Rule30/PentaTollEastStrikeGridFifoCadenceForbid.lean)
11011 at offsets 0 and 3. Each needs a pause strictly inside it. Since
pauses are far apart, the only possible change is between the fourth
and fifth samples. Every occurrence starts at some T(m)−4.

Conversely, for every q ≥ 19 with h+70 < 2^q choose m = 2^q+h+70.
The moving frame repeats the required rays after B(m) ticks. Removing
that delay places the start exactly seven ticks after slot boundary
2^q. [Drop.occurs](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropClock.lean)
therefore supplies infinitely many occurrences.

For any two observed start offsets a < b, the depth at time 2(b−a)
is the index j of the later pause. This follows from
T(j+1) ≥ 2T(j), even if intervening occurrences were missed. The
exact recording origin is T(j)−b−4.

## The late recording

To retrieve a cell at site i and tick t, put d = t−i and
L = floor(log₂ c). Whenever d ≥ L, read the recording at absolute tick

    2^(2d+5) + t mod 2^(d+1).

This tick is strictly later than c. It visits depth d at the correct
residue because the eastern half-line is blank at positive sites.
[Drop.spacetime](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropLate.lean)
gives a finite unknown-origin test for each such cell. In particular
every stationary site becomes readable from a late enough tick onward.

The station still needs to be located. Compare the two rows at ticks

    524288 · (2L+2)    and    S = 524288 · (2L+9).

In station coordinates every negative cell agrees, while the first
eight packet cells differ somewhere. In global coordinates group n
is sites −8n through −8n+7. Group rE differs and all groups farther
west agree. Any differing group n gives the upper bound rE ≤ S+8n
by the blank eastern region and causality. A finite check can now
certify the westernmost differing group without knowing how much
memory it needs in advance. [Drop.identifies](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropScan.lean)
proves the recovered value is exactly rE.

## Measured and reconstructed bits

Once the placement and U have been recovered, the reader evaluates
the ordinary [Cadence requests](../../../Rule30/PentaTollEastStrikeGridFifoCadenceReceipts.lean)
on the translated board. Every requested relative depth d falls into
one of three cases.

| Depth | Source |
|---|---|
| d ≥ L | Actual bit at the date above. An absent sample prevents acceptance. |
| 0 ≤ d < L | Initial row reconstructed from U, evolved to t mod 2^(d+1). |
| d < 0 | Blank by the eastern light cone. |

[Drop.cost](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropMemory.lean)
proves each simulated tick is strictly below c. This bounds the
simulated orbit time, **not** the decoder's running time or its
memory. At c = 0 there are no missed rays.

The test accepts only commands k ≥ L+8. The clock taps at ranks
3k+1 and 3k+26 are then sufficiently far west that both must use
the first case. [Drop.actualPair](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDropReceipt.lean)
proves the two dates differ and both recorded values are high.
They recover repetitions of the two simultaneous bits in
[Quarter.terminal](../../../Rule30/PentaTollEastStrikeGridFifoCadencePair.lean).
With phase zero this pair characterizes the exact terminal seed.
After a halt it recurs every forty commands. This recurrence lets the
reader discard any finite number of early commands.

## Glide without startup simulation

[Glide.detects](../../../Rule30/PentaTollEastStrikeGridFifoCadenceGlideDecode.lean)
uses the ordinary single compilation. For any fixed r ≥ 1 translate
the whole row by (r+1)E sites west. Write k = rE. The trajectory is

    x(t) = t − max(0, floor(log₂ t)−1).

Every relative ray −d is sampled for at least a full 2^(d+1)-tick
moving period. The first recorded high on a run from tick zero is
at tick 2^(k+1). If the unknown start c satisfies c < 2^k, its
observed offset a determines k = floor(log₂(a−1)) and then
c = 2^(k+1)−a. From this single recording the reader recovers
every raw spacetime cell, including the initial tape, directly from
physical samples. The guarantee does not extend to arbitrary late
starts on this variant.

## Verification

    lake build Rule30.PentaTollEastStrikeGridFifoCadenceDropDecode
    python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_drop
    python -m research penta_toll_east_strike_grid_drop
    python -m research penta_toll_east_strike_grid_drop --verify-stock

The last command needs the inverse preload tools. It independently
regenerates both controller prefixes. The small replays check the
clock cones, addresses, unknown starting ticks, both raw archives,
bounded startup simulation and the strict length increase on small
numerals. They do not simulate an entire universal run. The all-input
claims are Lean theorems.
