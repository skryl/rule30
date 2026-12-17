# A finite reader for every live Ribbon checkpoint

[Scope.certificate](../../../Rule30/CompassBellCrestScope.lean) recovers the
original word and elapsed period count from a single finite window
of a Rule 30 row. This includes every comparison on an infinite
silent run. The reader may report that it needs a wider window.
Every successful answer on a live row is correct.

## Row and resources

Use [Ribbon's pair arrangement](../crest_ribbon/README.md) and
the same period 143 on the left. End the patch immediately after
the raw word archive and put the period `10` on the right, indexing
outwards. The patch begins at 9 and uses `694 + 287m` cells for an
m-bit word. [ScopeMount](../../../Rule30/CompassBellCrestScopeMount.lean)
proves its exact geometry, including the case m = 0.

The two continuous detectors are unchanged. For the first
nonordinary operand pair at index i, their first reports are
`11101` at sites 13 through 17 on tick `11 + 286i`, then `0011`
at sites −2 through 1 on tick `40 + 286i`. An entirely ordinary
array is silent forever. These facts follow from
[ScopeOrbit](../../../Rule30/CompassBellCrestScopeOrbit.lean). Neither
detector uses any output from the reader.

A checkpoint is tick `286k`. It is live through k = i inclusive,
or for every k if the array is ordinary. A sufficient radius around
site zero is

```
703 + 287m + 1430k.
```

The caller supplies only the observed window. The values m and k
are unknown to the reader. Radii can be tried in increasing order.
The reader uses only sites 0 through the radius. It never evaluates
a source program or searches through possible words.

## How the reader works

All byte values here use the lower site as the low bit. Compare
eight sites with the intact wall at each grid point `20 + 143j`
and `123 + 143j`, from small to large. The wall bytes are 124 and
144 respectively. At the first mismatch, the following alternatives
identify the age.

* On the request grid the initial byte is 120, 122 or 126.
  [ScopeFront](../../../Rule30/CompassBellCrestScopeFront.lean) checks all
  eight-bit extensions of the five-site wave and all higher
  boundary inputs over four ticks. After every positive number of
  periods a live moving request excludes all three bytes and 124.
* On the cap grid the initial byte is 176.
  [ScopeCap](../../../Rule30/CompassBellCrestScopeCap.lean) excludes 176 and
  144 after every positive number of periods on a silent board.
  This holds for any suffix beyond the terminal.

If the mismatch is fresh, the first cap byte 176 at one of
`695 + 286n` determines the length n. Read the n following archive
bits. Every smaller candidate has byte 144 regardless of all
requests, by [ScopeArchive](../../../Rule30/CompassBellCrestScopeArchive.lean).

Otherwise, reconstruct the previous 286 rows. For each ordinary
tick with output y, solve for its predecessor x from high to low.

```
x[j−1] = y[j] XOR (x[j] OR x[j+1])
```

The five highest observed output bits must alternate. These five
updates force a single predecessor pair from any of the four
possible higher pairs, by [ScopeTail](../../../Rule30/CompassBellCrestScopeTail.lean).
Discard five sites of radius after every tick and repeat the age
test after 286 ticks. Any missing mismatch, failed synchronization,
short archive or exhausted budget yields no answer. An alternating
tail moves inward in the reconstructed rows, so the stated radius
suffices for every check. No assumption about the unseen suffix
is used to accept a smaller window.

There is one linear sweep per inverse tick and a linear scan per
checkpoint, using a row of scratch space. The sufficient radius
grows with both input size and elapsed time. The result is a
passive finite readout, with no constant radius bound.

## Independent replay

```sh
lake build Rule30.CompassBellCrestScope
python -m research compass_bell_crest_scope 000000010 --periods 2
python -m research compass_bell_crest_scope 00000 --periods 8 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_scope.py
```

The first example recovers `000000010` and 2 at tick 572, eleven
ticks before the first upper report. The second recovers `00000`
and 8 at tick 2288 on a permanently silent board. The replay uses
the forward light cone for the observation and an independent
eight-site lookup for the inverse sweep. It checks both detectors
at every tick through its observation horizon.
