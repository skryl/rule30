# One column reads the second generated symbol

On the [two-job Spruce installation](../spruce/README.md), watch site **−1056**
continuously. Read one bit per tick. The most recent 16 bits, oldest first, are

~~~text
1110101000001001
~~~

exactly once on input 1, ending at tick 6255. Input 0 never produces
them. No launch schedule or inspection of the first job is necessary.
The leading 1 disallows a match on the zero-padded startup history.

The [original 19-site receiver](../spruce_alarm/README.md) reads a complete
Queue band. A shorter horizontal word works too. At each tick compare sites
−1068 through −1056 with **1001111101011** in increasing order. All three
tests give the same answer at every tick on both inputs. Each also stays
silent after any one of the four individual vetoes of the positive run.

## Why keep the first bit?

| Run | Ending tick | Last 16 bits at −1056 |
| --- | ---: | --- |
| Original positive run | 6255 | **1**110101000001001 |
| Flip the second child at tick 6255 | 6888 | **0**110101000001001 |

The last 15 bits agree. A receiver using only the last 15 or fewer
samples of this site, without timing or other state, must give the
same answer at these two instants. That would either miss the original
launch or accept a false one 633 ticks later. This lower bound is specific
to the site, the desired output tick and the veto requirement. On the
two ordinary inputs alone the 15-bit test works.

This example detects a word on a fixed pair of jobs. A test for
a broken oscillator would additionally need an invariant cycle until
the trigger. The word here has no such requirement.

## Verification

[Scan](../../../Rule30/HiddenTileSpruceScopeScan.lean) checks six packed cones
through tick 9799 in the Lean kernel. [Scope](../../../Rule30/HiddenTileSpruceScope.lean)
connects those checks to actual rows, including the intervention tick.
[Tail](../../../Rule30/HiddenTileSpruceScopeTail.lean) uses the advancing stripe
to rule out all later hits. By tick 9756 the tap stays high forever.
[Result](../../../Rule30/HiddenTileSpruceScopeResult.lean) derives the source
equivalence, four vetoes and the indistinguishable suffixes.

~~~sh
lake build Rule30.HiddenTileSpruceScopeResult
python3 -m research hidden_tile_spruce_scope 1
python3 -m research hidden_tile_spruce_scope 1 --veto 3
python3 -m unittest discover -s tests -p test_hidden_tile_spruce_scope.py
~~~

The packed replay checks just the finite part.
