# A written digit of Y can reverse the next operation on X

Import `Rule30.TwoRenewChain`. The namespace is
`Rule30.Two.Renewal.Sign.Chain`.

The [renewal comparator](../renew_compare/README.md) chooses INC Y on a match
or saturating DEC Y on a miss. DECJZ Y tests that new value. Its zero
branch debits X, and its positive branch increments X. A final DECJZ X
tests the signed X result. The two banks use the
[signed arithmetic representation](../renew_sign/README.md).

* `program` gives the four source instructions with arbitrary labels
  satisfying these instruction shapes. The new zero signal on Y and
  the command on X are the same physical cell at the same tick.
* `installed` and `complete` give one finite patch, period two on the
  left and blank on the right. At **every tick** the fixed 137-cell
  detector fires iff the tick equals the designated date, the comparator
  misses and both initial operands are at most one.
* `measured` and `recaptured` locate the high cell of any newly written
  base-four Y digit in the running installation. Two ticks later the
  same bit enters the next command two sites farther west.
* `single`, `arithmetic` and `effect` describe flipping exactly this
  written bit in place at digit i. The decoded X input stays unchanged.
  The X command and signed X result both change iff
  `floor(Y / (2*4^i)) < 2`. The detector decision changes iff this
  holds and `X ≤ 1`. The edited run has no other possible hit.
* `changes` also covers an open continuation. Both branches preserve
  the same pending material beyond X and leave a guarded result.
  Both operands are supplied in advance. The construction uses each
  bank once. The altered run tests physical causality and can corrupt
  the source arithmetic.

Choose widths k and l with `Y/2 < 4^k` and `X/2 < 4^l` using integer
division. Put `D = (10*bit_length(b)+2)*(b+1)+2`. The Y command
arrives at `13*D+2`, the X command at `13*D+10+26*k` and the final
zero at `13*D+18+26*(k+l)`. Lean uses
`S = 2049*(D+2*(k+l)+115)` turns with stationary date `13*S+4` and
patch length `72*S+6*(k+l)+18`. Python checks a shorter guard.

## Replay

```sh
lake build Rule30.TwoRenewChain
python3 -m research two_renew_chain 1 1 1 0 1 9 --k 3 --l 2
python3 -m research two_renew_chain 1 1 1 0 1 9 --k 3 --l 2 --flip 1
python3 -m unittest discover -s tests -p 'test_two_renew*.py'
```

With X = 1 and Y = 9 the missed comparison selects debit on Y.
Its result 8 selects INC X, giving 2 and no alarm. A single flip at
site 1863 on tick 385 changes the Y zero signal. The X command at
site 1834 on tick 426 becomes debit, producing zero and a stationary
hit at tick 4359. Each replay observes both banks and the detector
in a single Rule 30 light cone.
