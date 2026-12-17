# Three samples of one column and one bit of memory

For every two-counter program compiled by the fixed eight-phase
[Script interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean),
a stationary meter can identify every complete period of the terminal
orbit from the timing of the high head samples. Its listener reads
column zero at offsets **0, 5 and 7** of each 524,288-tick round.

| Three observed bits | Listener action |
|---|---|
| Exactly one high | Keep the previous bit |
| 110 | Report if the stored bit is high, then store high |
| Any other word | Store low |

Start with the bit low. The listener receives no command numbers,
pulse dates or tape lengths. [The main theorem](../../../Rule30/CopperSoloResult.lean),
`Rule30.Copper.Solo.universal_receiver`, fixes the same meter seed
for every finite two-counter program and every initial state.

**There are two installations and one external connection.**
The source is an ordinary autonomous Rule 30 orbit on fixed blank
tails. The separate B75 meter takes a low pin at site −3 exactly
524,287 ticks after each high sample. An external moving reader still
tracks the unbounded source time and extent and supplies these pulses.
Generating their physical effect autonomously is open.

## What a report certifies

Every report ends seven ticks into a meter round. Its pulse coincides
with the delayed sample of a real phase-zero singleton at command
40k, following a phase-four singleton at 40k−20. The report completes
before the next source sample. There are no false reports, including
during startup. On a halting input every sufficiently late 40k return
receives a report.

## How three highs force a return

[The source encoding](../../../Rule30/CopperSoloSeed.lean) adds a self-delimiting
prefix of one to three bits to the original literal tape. This removes
dependence on the input clock rate modulo seven and preserves orbit
separation. The [moving reader](../../../Rule30/CopperSoloWalker.lean) observes
one physical Rule 30 cell per command. It waits a fixed number of
additional whole tap periods indexed by the eight phases.

```
phase       0 1 2 3 4 5 6 7
extra waits 0 4 3 4 2 1 1 2
```

These extra waits preserve both the sampled bit and chronological
order. The meter resets at each externally supplied pulse. Its
[seven-tick light cone](../../../Rule30/CopperSoloColumn.lean) spells 110
exactly for pulses whose preceding interval is 5 or 6 modulo seven.
Idle rounds produce a word of weight one. The first complete pulse
interval of every compiled input has residue one, so the priming
pulse cannot create a false report.

The [spacing proof](../../../Rule30/CopperSoloPair.lean) leaves exactly five
candidate transitions for a hot interval. The number over each arrow
counts source commands.

```
4 ──14──▶ 2 ──6──▶ 0
6 ──10──▶ 0
6 ──7───▶ 5
7 ──9───▶ 0
```

Only the top path has two consecutive hot intervals. These three
successive high pulses certify a [Minuet](../minuet/README.md) return
without any low-command pulses. The meter reads all intervening
aligned rounds, even across intervals of unbounded duration.

## Verification

`lake build Rule30.CopperSoloResult` checks the Lean construction.
`python3 -m unittest discover -s tests -p test_copper_solo.py`
checks both detector polarities for all seven meter states on two
eastern tails, with direct scalar and native Rule 30 replay when the
native runner is available. It also compares the exact clock formulas
with 124 small CTS trajectories. The finite replay uses no large
universal-table simulation.
