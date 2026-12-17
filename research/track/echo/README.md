# A halt detector that tolerates duplicate and missing copies

The [eight-rule interpreter](../uniform/README.md) has 143 physical
copies of each command in a [read window](../landing/README.md). **Any
nonempty subset of each high window suffices.** Losing 142 copies
in every window is allowed, even if a different copy survives each
time. Keeping all 143 also works.

[Lean verifies](../../../Rule30/TrackEchoCopies.lean) that, given delivery of
these high samples to the one-column input, the stationary alarm
fires exactly for halting two-counter inputs. The condition includes
quiet slots, so inserting unrelated highs is outside the guarantee.
Losing a whole high window is also outside it. Low commands require
no transmission.

**There is no autonomous sender yet.** Rule 30 really generates the
copies. Selecting these windows and carrying the signals back to
the receiver remain external obligations. No single initial-row
construction is known to satisfy them for all programs.

## One change to the receiver

[Diagonal](../../forward_loom/b75_diagonal/README.md) samples site 17 twice per
1,048,576-tick slot and keeps a four-state register. Silence preserves
the state. The new policy changes one entry on a high. Once the
receiver has seen 26 then 23, another 23 preserves that partial
match. The old policy reset it.

| High date modulo 35 | Waiting | Saw 26 | Saw 26 then 23 | Latched |
| --- | --- | --- | --- | --- |
| 26 | Saw 26 | Saw 26 | Latched | Latched |
| 23 | Waiting | Saw 26 then 23 | **Saw 26 then 23** | Latched |
| Other | Waiting | Waiting | Waiting | Latched |

The [machine invariant](../../../Rule30/TrackEchoMachine.lean) and
[converse](../../../Rule30/TrackEchoComplete.lean) prove this recognizes a
26 followed by one or more 23s, then 26, on consecutive high
arrivals. Any positive number of copies per original high preserves
that verdict, provided copies retain the original phase and remain
in order across commands. This [copy theorem](../../../Rule30/TrackEchoWord.lean)
does not require a fixed multiplicity or an upper bound.

## Why the extra 23s cannot fake a source halt

This step needs a fact about the actual source, because the original
[three-pulse theorem](../triplet/README.md) only accepts a single 23
between the 26s. A sequence 26, 23, 23, 26 would fool the new receiver
if distinct source highs could produce it.

The [alias calculation](../../../Rule30/TrackEchoAlias.lean) rules out both
that case and longer runs. Two consecutive authentic 23s right after
26 can only arise through a particular choice of the phase-five
appendant's residue. The second 23 must be ten commands after the
first. It occurs at command 7 modulo 8. From that command, **every**
allowed spacing to the next high gives a residue other than 23 or 26.
So a successful match on the unduplicated source already contains
the original exact triplet. [Source](../../../Rule30/TrackEchoSource.lean)
proves both directions.

The final [contract](../../../Rule30/TrackEchoCopies.lean) uses the fixed return
speed and the actual read windows. Once enabled site-17 slots carry
exactly the retained high arrivals, the detector at site −884 is
sound at every tick. After latching, it repeats every slot.

## Example

```sh
lake build Rule30.TrackEchoCopies
python -m research track_echo
python -m research track_echo --word 00100
python -m unittest discover -s tests -p test_track_echo.py
```

On payload 010 and input 00000, keeping one copy per high causes both
policies to report on command 220. Keeping every copy causes the
original policy to miss the report and the new one to report on 220.
Input 00100 gives no report in the tested interval. These examples
calculate the exact clock residues and replay receiver transitions
under the delivery assumption. They do not simulate a physical wire.
