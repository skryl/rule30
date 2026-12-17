# A register tracks every head of a terminating Lace queue

Keep the five-rule [Bobbin](../../forward_loom_bobbin/fifo/README.md) program,
the [Lace](../lace/README.md) input code and the interleaved bits
unchanged. On one ordinary Rule 30 orbit, watch **01 at sites 0 and
1 from tick zero**. The word appears iff the queue eventually empties.
The exteriors have period 155 on the west and are blank on the east.
An arbitrary finite payload can be added beyond the starting registers.

The same orbit carries two moving registers. One displays every
consumed head for three complete turns on every input. On equal
strings it continues to do so until the exact first empty tape. The
other register remembers the first discrepancy across all later
comparisons. No procedure supplies an intermediate equality answer.

## A physical write decision

At the start of turn three the generated tape is a concatenation of
0 for each X and 01000 for each Y. Take any pair a,b and let t be the
source command at the start of its printed block. Let r be the
disagreement flag for previous pairs. At command t+2 the low register
q shows a. The next instruction is selected by b alone. Its two outputs
use the previous physical state.

    q' = (NOT q) AND b
    r' = r OR (q XOR b)

The first result is the actual new head at t+3. The phase is four,
so a high appends 00110. The second result is sticky. Even
if the low register later contains the same value on two inputs,
an earlier disagreement can still suppress the stationary report.

## Timing and proof boundary

Write M = 20n+3 for the X/Y record count and Yₙ for the number
of Y records. Let K = 11M+1+5Yₙ and L = K+1. The script has L
[Duet](../../general/duet_clock/README.md) instructions. Each input bit controls disjoint
record slots, but the inverse encoding of the script can spread a
change over many initial cells.

* The first two turns take 10M+1 commands. Their records and
  complements are included literally.
* The next M+4Yₙ commands reproduce the third turn. Every block
  begins with two lows, a load of a and the physical comparison
  above. The remaining slots are direct printed symbols.
* The final Yₙ slots display zeros. If there was no disagreement
  these are exactly the last queue symbols. Otherwise reproduction
  of the live queue ends at turn three. Its subsequent growth is
  proved separately in [Lace](../lace/README.md).
* One final instruction tests the disagreement flag. It enables
  the return on equality only.

For zero-based command k use tick 150 + 3040(k+1). Put
T = 150 + 3040L and B = 2⌊(T+2)/3⌋ + 2. The register sites are
12B + 1056(L−k−1) + 4 and 32 places to its east. On equal inputs
the first stationary report is at T + 30B + 31. On unequal inputs
there is no report at any tick. The monitor needs none of these
formulas.

This is a finite projection with a scheduled output opportunity.
It does not expose a reusable unbounded queue to the registers, and
it does not prove universality.

## Proofs and replay

[Maps](../../../Rule30/BobbinLacePortMap.lean) · [Timing](../../../Rule30/BobbinLacePortProgram.lean)
· [Latch](../../../Rule30/BobbinLacePortLatch.lean) · [Head trace](../../../Rule30/BobbinLacePortTrace.lean)
· [All commands](../../../Rule30/BobbinLacePortAll.lean) · [Two physical outputs](../../../Rule30/BobbinLacePortRead.lean)
· [All-time detector](../../../Rule30/BobbinLacePortResult.lean)

```sh
lake build Rule30.BobbinLacePortResult
make orbit_fast
python3 -m research bobbin_lace_port 100 101
python3 -m unittest discover -s tests -p test_bobbin_lace_port.py
```

The default replay compares every specified register output with
literal symbol pops. The tests include all pairs through width four,
short physical register traces and native stationary return checks.
For complete moving-register cones add `--raw`. For every stationary
tick through the possible first report add `--station`. Both are
expensive even on tiny inputs. The latter is a finite cross-check.
Lean supplies the unbounded silence proof.
