# A generated false alarm at a genuine deletion

A productive cyclic tag run that never reads a marked one can show the
complete physical write of the Siren flag. Even a reader handed the
**true end of the deletion**, the address, the remaining tape, the command
count, the initial tape length and any fixed clock phase cannot recover
the missing decision from the moving movie starting there.

The obstruction concerns the ordinary Queue installation and a reader
with no retained history at that instant. A reader recording the head at
the true **start** of the deletion has more information. A second device
at a fixed laboratory location also has a different reference.

## Two legal inputs

Use the same cyclic tag table in both runs. The appendants in order are
`1`, `0`, `00100`, empty, empty. Mark phase four, counting from zero.
Let `A` be three copies of `01000` followed by `5r` zeros, and `B` be
`1000` followed by `5s` zeros.

| Run | Initial tape | After consuming the initial tape | Four pops later |
| --- | --- | --- | --- |
| Quiet | `A 1 B 0 0100` | `00010 00100` | `0 00100` |
| Marked | `A 0 B 1 0100` | `00001 00100` | `1 00100` |

The exchange moves a single one between phase-zero positions. No initial
symbol triggers a mark. The marked run reads its first marked one in the
last column. The quiet run consumes its zero and returns to phase zero
with `00100`. That tape regenerates itself every five pops forever.

## Where the two readings collide

Let `N` be the common input length and `j = 12(N+4)`. The Siren compiler
has now run `4(N+4)` commands. The critical bit sits at address `j`,
followed by three zeros and the encoded `00100`. Write `U = P · 2^j`,
where `P` is the panel period in Rule 30 ticks.

```text
Quiet   true zero pop begins ─── 2U ─── false one launch ─── U ─── deletion ends
Marked                                  true  one launch ─── U ─── deletion ends
```

The moving rows agree from the two one launches onward. The apparent
one launch in the quiet run satisfies the physical Siren response,
yet it is inside the zero pop. Both genuine deletions end with the same
surviving queue at address `j+3`. The marked command then appends `0110`.
The quiet command has finished and the same evolution belongs to other
instructions. A test of the later physical write alone loses that
distinction.

For any positive modulus `m`, changing input bit `i` from zero to one
increases the initial rank by `2 · 4096^i`. Among any `m+1` consecutive
candidate positions `15+5r`, two gains have the same residue. Use that
pair for the exchange. The quiet run now reproduces the entire marked
movie at a positive delay divisible by `m`, including its initialization.
The common prefix and the address can be made arbitrarily large.

## Verification

[QueueVeto.lean](../../../Rule30/QueueVeto.lean) proves `collision` and
`noRestart`. [QueueVetoClock.lean](../../../Rule30/QueueVetoClock.lean) proves
`noFilter` for continuous moving-row tests. The
[physical path calculation](../../../Rule30/QueueVetoPath.lean) recovers the
exact address and elapsed ticks of any genuine Queue visit.

```sh
lake build Rule30.QueueVeto
python3 -m research queue_veto
python3 -m unittest discover -s tests -p 'test_queue_veto.py'
```

The Python checks compute the large timings arithmetically and replay
both source programs. A separate direct Rule 30 replay compares the
complete moving supports of `00` and `10` on the small empty-header
panel. An optional diagnostic flips the corresponding cell in both
runs after deletion and confirms that the alias survives. The full
program proof uses only autonomous evolution.
