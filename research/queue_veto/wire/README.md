# Which queue cells a receiver has to leave free

A single cyclic tag program can write **any prescribed assignment**
on n actual Rule 30 taps, for every n. All source inputs of a given
width use one calibrated Binary clock. Every command before the read
has its unique physical duration.

This also imposes a constraint. A fixed [active-low panel](../../../Rule30/CouplerBit.lean)
at the generated head can accept **at most one tape per head value**
on that clock at that command. The lower taps include the rest of
the data. Freeing unrelated cells cannot recover them.

## How to generate the assignments

Use cyclic appendants `(0, 1)`. Encode each desired source zero as
`10` and each source one as `01`. Every pair makes one genuine
one-bit write. At command `K = 2n` all initial symbols are gone
and the n newly written symbols form the entire tape.

The clock starts from a quiet Canal wall, phase nine through −3,
with `101` at −2 through zero and blank east. The header begins at
−1. Each clock unit is two Rule 30 ticks, and the common age origin
is `2^(2n)`. The input selects the starting point on the carrier.
[Mount](../../../Rule30/QueueVetoWireMount.lean) gives a finite patch on fixed
periodic backgrounds and proves the final readings on its ordinary
orbit. No cell is changed at runtime.

For the Binary encoding, a symbol b after a prefix p fixes the value
at tap `K + length(p) + 1`. It is b XOR a reference value depending
only on the clock, K and p. Appending a later suffix cannot change
this value. The original Queue has the same property at tap
`K + 3 · length(p) + 1`, with K measured in its rank units.
[Program](../../../Rule30/QueueVetoWireProgram.lean) chooses symbols in order,
cancelling each reference polarity to obtain the requested raw bits.

For n = 3, the moving coordinates are −18, −20 and −26. At tick t
the physical sites are those coordinates plus t.

| Generated symbols | Actual tap values | Tick |
|---|---|---:|
| 000 | 101 | 2,086 |
| 001 | 100 | 3,046 |
| 010 | 110 | 2,582 |
| 011 | 111 | 3,542 |
| 100 | 010 | 2,338 |
| 101 | 011 | 3,298 |
| 110 | 001 | 2,834 |
| 111 | 000 | 3,794 |

The rows have input-dependent launch dates. These readings do not
provide a stationary alarm or a way to select unknown launch times.

## Constraint on a simultaneous receiver

Fix the clock, command and any known source prefix. Leave f following
taps unconstrained. Require the Canal half-line to include the next
tap and all lower ones at the read. Even with arbitrary variation
away from the data taps, the number of distinct suffixes obeys

| Canal requirement in moving coordinates | Maximum number of suffixes | Necessary for all n-bit suffixes |
|---|---:|---|
| Fixed placement and phase | 2ᶠ | n ≤ f |
| Fixed placement, any phase | 13 · 2ᶠ | n ≤ f + 3 |
| Any placement and phase | 533 · 2ᶠ | n ≤ f + 9 |

The last two bounds use the temporal and spatial periods of the
wall. These are upper bounds. They make no claim of attainability.

The proof compares arbitrary rows passing a finite-band parse.
Equality of the remaining taps determines the suffix. Binary tapes
must respect the calibrated capacity. For the original Queue the
end code removes that extra assumption. A fixed panel also forces
the 30 cells immediately west of the pin. With the same head, the
pin agrees, and so do all lower taps. Even two generated words
`b0w` and `b1w` cannot both use that panel at the same command.

A different calibration for each input, a delayed comparison after
the parse, or an interface that leaves the deep taps available
falls outside this restriction.

## Verification

- [Tap polarity](../../../Rule30/QueueVetoWire.lean), [panel test](../../../Rule30/QueueVetoWirePanel.lean)
  and [known prefixes](../../../Rule30/QueueVetoWirePrefix.lean)
- [Counting](../../../Rule30/QueueVetoWireCapacity.lean) and
  [application to generated words](../../../Rule30/QueueVetoWireLimit.lean)
- [Source](../../../Rule30/QueueVetoWireSource.lean), [shared clock](../../../Rule30/QueueVetoWireClock.lean)
  and [physical output](../../../Rule30/QueueVetoWireMount.lean)

```sh
lake build Rule30.QueueVetoWireLimit
python3 -m unittest discover -s tests -p 'test_queue_veto_wire.py'
python3 -m research queue_veto_wire
```

The replay computes the taps and reference polarities, constructs
the actual finite patch and evolves every installation through its
generated read for widths one through four.
