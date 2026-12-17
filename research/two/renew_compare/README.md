# Compressed first common zero

Import `Rule30.TwoRenewCompare`. The namespace is
`Rule30.Two.Renewal.Compare`. The source is the ordinary
`a+b+4`-label table in [TWO_RENEWAL.md](../renewal/README.md).

Set `p=a+1`, `q=b+1` and `w=bit_length(b)`, with `w=0` for `q=1`.
The source visits X zeros on rounds `x+p*i`. At each `i=0,...,q-1`
the compressed program compares these two words of width `w`.

| Operand | Loaded value |
| --- | --- |
| X | `(x+p*i) mod q` |
| Y | `y mod q` |

The X list repeats after q entries and a match can always be lifted
past the initial Y countdown. Consequently these comparisons suffice
even when X and Y are unbounded. No joint period, gcd, comparison
outcome or halting time goes into the input. Each literal command
reads only its own operand. Inverse preparation of the dense row can
mix many commands at an initial site.

## Physical cost and result

The search takes `T=(10*w+2)*q` turns of 13 ticks apiece, independent
of a, x and y. For the moving row, `budget` bounds the support by
`13365+211*T` sites with left period 12238 and a blank right exterior.
Thus even a family with very large p uses `O(q log(q+1))` sites.
The stationary variant has the usual extra sealing and padding.

* `accepted` links packet 0 exactly to source halting. On a miss the
  packet remains 4. Both states can enter another five-state device.
* `stationary` and `divides` put the fixed 137-cell detector at the
  single possible date `13*2049*(T+106)+4`, accepting if and only if
  `gcd(p,q)` divides `abs(x-y)`.
* `report`, `complete` and `unique` give a second installation with
  one 12-cell marker, word 2857, at site `-4-floor(6*t/13)`. It
  occurs exactly on the first match, at
  `t=(130*w+26)*i+130*w`. The marker is excluded at every other
  ordinary tick, including after the search ends.
* If `y<q`, `direct` gives the first source visit as `n=x+p*i`.
  In general `decoded` lifts n by the smallest nonnegative multiple
  of `lcm(p,q)` bringing it to at least y. This is a decoding step
  only. With `x=a,y=b`, the theorem `lcm` gives `p*(i+1)=lcm(p,q)`
  directly from the observed date.
* `batch` and `watch` also work for any two equal-length lists of
  bounded unsigned words supplied separately. They find the first
  pair with equal low w bits.

## A two-wire comparison gate

The bit pairs arrive low bit first. Each comparison takes ten turns.
The five-state packet represents a prior success by 0, a valid
prefix by 4 and a mismatch by 3. The two operands never choose the
same command. The three command runs below each start with the
listed opcode, then use rotations 140453 for the remaining turns.

| Run | First opcode | Turns | Time of literal |
| --- | --- | --- | --- |
| Setup | 53981 | 2 | fixed |
| X | `165510+262144*Xbit` | 4 | 26 |
| Y | `184645+262144*Ybit` | 4 | 78 |

`bit_law` preserves states 0 and 3. State 4 stays 4 on agreement
and becomes 3 on mismatch. A final fixed true terminal latches
success and rearms the next candidate. `op_quiet` excludes the
marker throughout the ten-turn comparison block.
`inputs` locates the two bits on the actual moving row, 52 ticks
apart. `interveneX` and `interveneY` change either one on the
running orbit and preserve the unread control tape.

The stationary theorem `switch` gives the complete remaining
detector schedule after changing exactly one raw cell. It agrees
with replacing just that one bit of that one candidate.
`reject` shows that for coprime periods any bit of either word
at the unique match can suppress the alarm. Conversely, for
`p=q>1` and `x=0,y=1`, `absent` excludes every unedited alarm
and `force` shows that a low-bit edit of either operand on any
candidate makes the stationary detector fire.

## Replay

```sh
lake build Rule30.TwoRenewCompare
python3 -m research two_renew_compare 2 3 2 99
python3 -m research two_renew_compare 3 3 0 1 --stationary --flip 2 0 1
python3 -m unittest discover -s tests -p test_two_renew_compare.py
```

The first example finds candidate 3 at tick 1118, then decodes
the actual first source visit 107. The second flips bit 0 of Y
on candidate 2. Python checks shorter stationary padding, so its
stationary date can be earlier than the uniform Lean date.
The tests use `preload_fast` for the long cones. They also sample
moving interventions numerically. The theorem `switch` concerns
the stationary detector.

The compression exploits the arithmetic progression of each clock's
zero dates. The program stores the required residues externally
and the live Rule 30 packet decides equality and retains success.
This does not supply autonomous, unbounded growth of two writable
registers or arbitrary new reload constants from the current packet.
