# An eight-phase parity family with one stationary pulse per latch cycle

The [Coda clock](../coda/README.md) supports the moving binary Queue and a stationary listener on a single Rule 30 row. This family takes **three literal input bits**. Its installer never simulates a command, tests parity, or looks up a halting date. A physical return through site 2 computes parity in every round. The detector at −948 reports every 530,800 ticks on four positive inputs. On four negative inputs it remains silent forever.

## Source computation

Use the eight-phase [Latch](../../double_relay_bobbin_track/latch/README.md) with payload `11110`. For any h ≥ 0, let D = 2ʰ. The input word has 21D bits. Its only constrained positions are the multiples of D. These are all zero except for independent a, b and c at offsets 10D, 14D and 18D. Each other position is free.

After h sweeps, exactly those 21 cells survive. This takes 840(D−1) literal commands. [Pass](../../../Rule30/CopperTrillPass.lean) checks the eight reduced cases in the kernel and [Source](../../../Rule30/CopperTrillSource.lean) extends them for all time.

| a b c | Behavior after thinning |
| --- | --- |
| 000 | Reaches the 40-command singleton after 880 more commands |
| 011, 101, 110 | Reaches it after 1,320 more commands |
| 001, 010, 100, 111 | Enters a wider cycle, with no latch triple at any time |

Let J = 840(D−1) + 1,320. Starting at this common alignment, the three highs at offsets 0, 10 and 20 occur together exactly at J+40i on even-parity inputs. On 000 this intentionally discards 11 earlier recurrences.

## Stationary computation

The literal program and original input tape start at site 3. A separate western field contains a finite startup and a repeating 40-entry station script. Each selected input controls its own update tables, independently of the other two. The station has four possible return states. The three-state rotation both supplies unbounded moving ranks and selects one of three possible slots each round, in order 2, 1, 0.

In the selected slot, the site-2 returns after the first, second and third entries contain the complements of a, a XOR b and a XOR b XOR c. The third is the even-parity result. One more inversion starts a lamp burst precisely for a positive result. [The causal test](../../../Rule30/CopperTrillResult.lean) toggles site 2 once on any of the three returns. That reverses the final indicated value and the first lamp window on both positive and negative cases. These edits are separate diagnostics.

The burst lasts four, five or six entries, identifying its slot. [Pulse](../../../Rule30/CopperTrillPulse.lean) checks every tick of one column with a fixed pattern of positive and negative 4,096-bit windows. The three possible slots normalize to a single date. No prior phase, counter or clock is passed to the detector. Each entry takes 13,270 ticks.

With n extra startup entries, the first positive date is 40,913 + 13,270n and subsequent dates add 530,800. Dates refer to the first bit of a complete detector window. Taking n = J−1 aligns every report with the corresponding source command via the same date formula `13,270(j+2)+1,103`. The shorter n = 0 version also computes the same recurring predicate.

## Scope

[Bridge](../../../Rule30/CopperTrillBridge.lean) proves that the same orbit supplies every literal moving command head and all unique moves. The local match sequence equals the aligned moving-head alarm sequence. The two signals are derived independently from the same initial data. Their physical dates differ, and the moving heads have no demonstrated causal path to the stationary decisions. The western field is eventually periodic per script. A common exterior for all scripts, and a general interface for the universal compiler, remain open.

## Replay

- `lake build Rule30.CopperTrillResult`
- `python3 -m unittest discover -s tests -p 'test_copper_trill.py'`
- `python3 -m research copper_trill`

The tests compare all eight inputs across four thinning depths and two arbitrary filler patterns, and check nine stationary rounds symbolically. A finite AVX-512 replay of the short startup with the literal eastern fields checked 41 entries each for 011 and 010. The first reported only at 40,913. The second gave no report.
