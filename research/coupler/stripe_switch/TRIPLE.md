# One selected gate acts on both target values forever

Three independent input pairs choose one of the four unary
Boolean commands. Each 14-tick cycle shows both rows of the
chosen truth table at **the same target**. The output and its
neighbor then issue a second command. One of these second
commands overwrites a memory bit and the other preserves a
distinction between its two possible old values.

The selection also determines where an unbounded family of
[larger controllers](TOWER.md) begins. A settled period of any
higher target identifies the original command, even if the
starting phase is unknown.

## Six inputs

A ray j is ordinary site j−t at tick t. Through site 139 use the
[fixed periodic background](README.md). From site 140 eastward
use the following integer's bits, low bit first, followed by zeros.

```text
0x3ff0496b2217fea086434c2fdde3c59d400ff5a811c76
```

Load arbitrary bits into the following six sites, all initially
zero. No cell is modified after initialization.

| Input sites | OR computed at tick 1 | Ray carrying it |
|---|---|---:|
| 188 and 189 | A | 189 |
| 232 and 233 | B | 233 |
| 279 and 280 | C | 280 |

The first high among A, B and C selects the command. A high
in A has priority over both other inputs.

| Selection | Command on 283 | First seven-tick difference | Next commands on 285 |
|---|---|---:|---|
| A | Hold | 197 | Hold, clear |
| B with A low | Set | 388 | Invert, clear |
| C with A and B low | Invert | 328 | Set, invert |
| All low | Clear | 319 | Set, hold |

## From computed bits to new writes

At tick 24 ray 233 contains B AND NOT A. At ticks 30 and 45
ray 280 carries NOR(B,C), then OR(B,C). At tick 117 rays 279
and 280 hold A OR B and A OR (C AND NOT B). The entire prefix
through 280 is now on a 14-tick cycle.

Add 14n to every date below for any n ≥ 0. These are actual
values on the uninterrupted orbit.

1. At tick 296 the two cells 281 and 282 hold the command.
   The target 283 holds q = (NOT A) AND (B OR C). At tick 297
   the same target holds the result of applying the command to q.
2. At tick 299 the pair from tick 117 is back on 279 and 280.
   Both local OR terms along its two eastward updates are high.
   At tick 300 its two complements therefore occupy 281 and 282.
   This is the very same command as at tick 296. Target 283 now
   holds NOT q. Tick 301 delivers the other truth table entry.
3. On both contacts the companion 284 starts low. The new values
   on 283 and 284 at ticks 297 and 301 control the next update
   of memory 285. The table shows the two operations. After each
   update, memory 285 holds NOR(A,B). The other cells continue
   evolving until the next round.

The prefix through ray 388 repeats at ticks 294 and 308.
Between ticks 294 and 301 its first disagreement is at the
position listed above. This is the first seven-tick disagreement
at every subsequent starting date. The [rank construction](TOWER.md)
then gives infinitely many separated controllers with increasing
periods.

Even two executions started at unrelated sampling phases must
differ at every higher controller if they select different
commands. In each period they write opposite answers to equal
old targets at least once. Here the compared targets are at
their own rank positions, which can differ. A constant XOR of
the target streams would align the first seven-tick differences.
The six possible nonzero distances between those positions all
force incompatible western phases. This proves that either target
values or their consecutive changes distinguish the commands.

## Proof and replay

The [packed forward computation](../../../Rule30/CouplerStripeSwitchTripleBits.lean)
incorporates the actual western boundary. Lean checks all 64
assignments by kernel reduction. The prefix returns give the
infinite statements. The main results in
`Rule30.WriteChain.Switch.Triple` are
[seen](../../../Rule30/CouplerStripeSwitchTripleEvidence.lean),
[transfer](../../../Rule30/CouplerStripeSwitchTriplePass.lean),
[restored](../../../Rule30/CouplerStripeSwitchTripleNext.lean),
[identify](../../../Rule30/CouplerStripeSwitchTripleReach.lean)
and [programs](../../../Rule30/CouplerStripeSwitchTripleResult.lean).

The [separate replay](coupler_stripe_switch_triple.py) builds the
patch from four temporal profiles and evolves the actual initial
row. The optional upper run samples one representative of each
command at tick 100000. These particular larger addresses and dates
are numerical results. It checks all 28 relative phase shifts for
each pair of representatives.

| Decoded command | Target | Raw period |
|---|---:|---|
| Hold | 50121 | `1101000000101110000001000010` |
| Set | 19335 | `1010000001001011111001011001` |
| Invert | 37684 | `1011000011010011100110101111` |
| Clear | 23538 | `1110011100111110110001100010` |

```sh
lake build Rule30.CouplerStripeSwitchTripleResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_switch_triple
python3 -m research.coupler.stripe_switch.coupler_stripe_switch_triple
python3 -m research.coupler.stripe_switch.coupler_stripe_switch_triple --upper
```

The two old target values are generated by the orbit. They
are not a freely chosen sequence of new operands. The selection
is fixed by the initial six bits. Changing it autonomously from
round to round while preserving independent unbounded memory is
still open.
