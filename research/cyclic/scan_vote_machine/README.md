# A live majority of three independent inputs controls halting

Run the cyclic tag program **(ε, 10000, 10000, 1, 1)** on any tape
starting with `000AB` followed by zero or more `0d000` groups. Choose
A, B and every d independently.
A single Rule 30 orbit produces a vote on three bits. The first two
are the raw prefix choices. The third is the output of a scan of the
entire variable-length payload.

[Vote.Source.correct](../../../Rule30/CyclicScanVoteMachine.lean) proves the
following exact equivalence at all lengths. **The cyclic tag machine
halts if and only if two consecutive lows ever occur at site −26.**
The test runs on every ordinary tick. It never reads a clock, the
tape length, a scan date or a phase.

## Which source computations stop?

Let h be the number of true payload digits and E the bit [h>0].
After consuming all input letters the source is in phase zero.
A and B each put a single 1 at the front of the generated tape.
Each true d has appended the five-bit block `10000`.

| Prefix AB | Generated tape | Next action | Halt |
|---|---|---|---|
| 00 | h blocks | Each high reaches phase zero and erases | Always |
| 01 or 10 | 1 then h blocks | The prefix one erases. Each block now regenerates at phase one | Exactly when h=0 |
| 11 | 11 then h blocks | The second one adds another block. All h+1 blocks regenerate at phase two | Never |

Thus the source runs forever exactly when at least two of A, B and
E are high. [Source](../../../Rule30/CyclicScanVoteSource.lean) proves this
using the single-letter tag transition. The physical encoder copies
each payload digit into its own record. It computes neither h nor E.

## Where the three operands meet

Write m for the number of payload digits. Install the
[physical scan](../scan_canal/README.md) on the m pairs `(d,0)`.
Use its eastern boundary at site J and the
[15-tick voter](../scan_vote/README.md) immediately west of that site.
At s = 213+14297m the western preparation supplies the whole voter
except for its final operand. The scan itself supplies E.

| Tick | Sites | Raw bits |
|---|---|---|
| s | J−13, J−10, J | A, B, E |
| s+15 | J−17, J−16, J−15 | 1, 0, majority(A,B,E) |

The fresh result is the last bit of a Coupler. A low launches a packet
and drains the stationary Meter. A high locks it into the live cycle
`1 → 11 → 1` forever. A packet changes a later append to `10`, then
the queue reads `0` and empties. The first `00` at −26 follows 73 ticks
after that changed append. The start of the finite patch is always 42,
and the exterior periods are 533 on the west and 26 on the east.

For m=1, the ordinary rows for `0000101000` and `0000100000` use
exactly the same western preparation. The first has a single active d
and the second has none. Both reach the voter at tick 14510 with
A=0 at 141770 and B=1 at 141773. Site **141783** supplies respectively
1 and 0. At tick 14525 the result is at site **141768**. On the first
orbit the detector stays silent. On the second it first fires at 460611.

[Assign](../../../Rule30/CyclicScanVoteAssign.lean) and
[Intervene](../../../Rule30/CyclicScanVoteIntervene.lean) prove that replacing
the three literal operands on row s by any three new bits gives the
corresponding verdict, with no changes elsewhere. Changing one bit is
a one-cell edit. In particular, flipping just the generated E reverses
the verdict when the two prefix choices disagree. It cannot change the
verdict when they agree.

## Longer chains and scope

[Install](../../../Rule30/CyclicScanVoteInstall.lean) also supports an arbitrary
finite list of fresh voter pairs on one installation. Each pair with
different bits preserves the live result. An equal pair forces its
value. A separate priority bit at the final Coupler can force a release
one whole lap earlier. These extra controls describe hardware trials
outside the single-voter source theorem. The same chain can follow
[all prescribed scans of Echo](../scan_echo/README.md) on its padded
input family.

The single-voter reduction is for this restricted, decidable input
family. Its distributor uses physical scan duration for E and literal
copies of A and B. It does not show an unbounded cyclic tag machine
producing arbitrary new voter pairs.

```sh
lake build Rule30.CyclicScanVoteMachine
make orbit_fast hidden_tile_pin
python3 -m research cyclic_scan_vote_machine 0000101000
python3 -m research cyclic_scan_vote_machine 0000100000
python3 -m research cyclic_scan_vote_machine 0000101000 --edit scan --extra 0101
python3 -B -m unittest discover -s tests -p test_cyclic_scan_vote_machine.py
```

The replay records every possible vote, all Meter commands and each
alarm sample through the later possible date. It then runs the source
calculation as an independent check. Permanent quiet follows from Lean.
