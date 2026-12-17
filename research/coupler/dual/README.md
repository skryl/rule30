# A single periodic word for unlimited Wicket waiting

Consider this three-symbol rule. The row selects the current symbol
and the column selects its right neighbor. Apply the rule to every
adjacent pair, shortening a finite word by one each time.

| Current | 0 | 1 | 2 |
|---|---|---|---|
| 0 | 1 | 0 | 0 |
| 1 | 2 | 0 | 0 |
| 2 | 0 | 2 | 2 |

The target is the endless repetition of **11020200111**.

[Lean proves](../../../Rule30/CouplerDualResult.lean) the following equivalent.

* Some [ready Wicket](../wicket/README.md) stays quiet forever under
  ordinary Rule 30 with an unrestricted choice of the initial east.
* For every positive `n`, some ternary word of length `2n` yields
  the first `n` target symbols after `n` applications of the table.
* The infinite target has an infinite-word preimage at every depth.
* Some family of infinite words contains the target and gives
  every member at least one predecessor in that family.

Thus one positive route is to exhibit such a family. If a depth
`n` instead fails the finite test, **every** ready gate has a
first low at an index strictly below `ceil(n/11)`. Existence
of preimages at all depths remains open.

## From a triangle to physical cells

At sites `i,i+1`, read one symbol per ordinary tick. Use 0 for
`1*`, 1 for `01` and 2 for `00`. Together the center and the
OR of the pair determine the symbol. Rule 30 gives

```text
western bit now = center bit next tick XOR pair OR now.
```

The western bit and current center form the next pair to the
west. This gives [exactly the table](../../../Rule30/CouplerDual.lean).
One ternary step moves the reading one site west while its
positions represent ordinary time.

A successful depth-`n` word [constructs a binary patch](../../../Rule30/CouplerDualLaunch.lean)
of `n+1` cells. Read the first symbol at each layer, writing 1 for
symbol 0 and 0 otherwise, and reverse the list. Install the patch
at site `a` with phase-2 Flare to the west and zeros to the east.
The physical pair at `a,a+1` prints the target for `n` ticks. The
proof imposes no consistency condition on the input ternary word
beyond passing the test.

After eleven matching symbols, [the physical gate is ready](../../../Rule30/CouplerDualRead.lean)
even when it started outside the gate family. Six matching
symbols exclude a firing word on a ready strobe.
[Two finite projections](../../../Rule30/CouplerDualBand.lean) establish
these transitions for arbitrary eastern continuations. Thus a
triangle with `n ≥ 11(k+1)` realizes `k` quiet visits after startup.
Compactness converts unbounded finite successes to a single
infinite orbit. That orbit need not have a periodic eastern tail.

## Replay

[The independent tests](../../../tests/python/coupler/test_coupler_dual.py) compare the
scalar table with a bit-parallel calculation on all 729 six-symbol
words. They recover a patch starting at `0100` that reaches an
armed gate after eleven ticks. They also extract a depth-6,039
triangle from the [long Cell example](../cell_replay/README.md), rebuild
the patch and replay it with a different eastern tail. These
examples verify the two directions at finite depths. A
queue-controlled release remains a separate requirement.

```sh
lake build Rule30.CouplerDualResult
python3 -m unittest discover -s tests -p test_coupler_dual.py
```
