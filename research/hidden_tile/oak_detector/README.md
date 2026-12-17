# A fixed vertical alarm for an arbitrarily delayed Queue wake

Oak reuses the [Ash](../ash/README.md) Queue aperture every
153,004 ordinary Rule 30 ticks. A two-bit card performs a lookup
on the preceding generated bit. Its answer launches a new Queue
job. The new output becomes the next selector, all on one orbit.

**No clock is needed at readout.** Record site −8,720 at every
tick starting at zero. Search for the one 31,291-bit word
[`WORD`](hidden_tile_oak_detector.py). The same word works on
every round, card stream and permitted continuation. This is a
bounded vertical detector. It can report a match only after the
last bit arrives, 31,290 ticks after its start.

## Exact statement

In [Lean](../../../Rule30/HiddenTileOakAlarm.lean), `Ready.decode` proves

```text
found (run x) t  ↔  ∃ k, t = 153004 k + 13012 and marked x k.
```

Here `marked` means the actual Queue aperture is occupied as
specified by Cedar. The proof uses the independent
[raw launch and return laws](../../../Rule30/HiddenTileOakRun.lean).
The times on the right are a theorem about every match. The
test on the left has no input-dependent alignment or delay.

For each n, install identity cards except for a reversal at round
n. With selector zero, the first n jobs stay low, then all further
jobs show a mark. The theorem `first` gives the first match at
153004 n + 13012. It finishes at 153004 n + 44302. No edit is made
during the run. The comparison installation with all identity
cards agrees right of site −153004 n − 4 and stays low forever.
The late choice is stored in the initial conditions.

## How the word rules out false matches

Each turn has a [certified wave](../../../Rule30/HiddenTileOakPulse.lean)
beginning at tick 153004 k + 12967. An occupied turn removes
three highs at offsets 44, 46 and 48. After the first 53 ticks
the same period-101 pattern continues through offset 121714.
The proof allows **any bits whatsoever** during the 31,289
remaining ticks and the entire startup gap.

The target begins at wave offset 45. Its first eight samples are
`00000001`, unique there among complete eight-bit windows inside
either certified wave. Near the end, a known high at offset
121713 rules out starts that still cover it in the first seven
samples. Any start later in the gap would have to contain the
next wave's common header `0011101`, or its initial part. The
[period reduction and six boundary checks](../../../Rule30/HiddenTileOakDetector.lean)
prove neither can match. The terminal version `SignalsUntil.decode`
also allows the last wave to continue on stock forever.

## Scope

This construction supports unbounded preset delays and a recurrent
one-bit selector. For ultimately repeating menus, [the encoding
theorem](../../../Rule30/HiddenTileOakCode.lean) supplies a periodic exterior
which may depend on the menu. The [finite menu construction](../oak/README.md)
now uses one fixed period-101 west and blank east across all
delays and all parity inputs. The response reports
occupancy of a job. Relating that event to an unbounded tag
computation with unknown halt time remains open.

Run `python3 -m unittest discover -s tests -p test_hidden_tile_oak_detector.py`
to check the word against synthetic waves with adversarial gaps.
These tests exercise the detector interface. Lean proves the
connection to ordinary Rule 30 runs.
