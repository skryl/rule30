# A stationary bit detects the generated Flag

At site **−287**, read one bit every tick from initialization.
[Reed](../../../Rule30/CouplerReed.lean) reports when the following ten
readings agree, with no date or direction supplied to the observer.

| Ticks ago | 637 | 350 | 349 | 347 | 344 | 343 | 342 | 339 | 13 | 0 |
|---|---|---|---|---|---|---|---|---|---|---|
| Bit | 1 | 0 | 1 | 0 | 1 | 1 | 1 | 0 | 1 | 0 |

An exact 638-bit word has the same first report. Read
`1011010111100` 49 times, then a zero. The observer only reads the
column. Both tests run continuously, including during setup.

## Generation, read and alarm

Use [Flag](../../copper/flag/README.md) with its seven appendants and the same two
input alternatives per n. The short branch generates `0110`, then
copies n records before reaching that mark. The long branch writes
forever with no mark. The [encoding](../../../Rule30/CouplerReedEncode.lean)
uses the same two periodic backgrounds. Only the literal input site
differs at fixed n.

The [read proof](../../../Rule30/CouplerReedResult.lean) connects the
generated head at K, its physical tap at 31 and eventual source
exhaustion to the two stationary tests. The tap is reached at S.

* At S+72 the sender emits the packet on a marked head.
* At S+975 the packet reaches the seventh station west.
* At S+976 the first missing high at that station completes both tests.
* Neither test ever reports on the long branch.

This is a deeper installation. The common odd strobe count is unchanged.
Calibrate the stride at K+1300 so the [strip return](../../../Rule30/CouplerReedPanel.lean)
reaches through −1268 at S. The entire light cone needed through
S+976 at −287 agrees with the sender, since −287−976 = −1263.

## The same receiver for two generated symbols

On [Fuse](../../../Rule30/CopperFuseRead.lean) the first two symbols of the
generated record at K are a and b. At S site 31 supplies the head a
and site 29 supplies the transported complement of b. The
[ordinary orbit](../../../Rule30/CouplerReedFuseResult.lean) computes NAND
at site 29 at S+2. Site 8 carries that result at S+43.

* With 00, 01 or 10 the first report is S+978.
* On 11 neither test ever reports.

These two extra ticks account for the gate. The same observer detects
a generated mark anywhere on the Fuse tape and eventual exhaustion.
The proof uses Fuse's two strides, selected by b. Identifying the
second physical operand with the rank K+2 tap requires a separate
spacing condition.

## Diagnostic copies

Each copy retains all earlier columns, including windows spanning
the edit. These [causality checks](../../../Rule30/CouplerReedCausal.lean)
use the ten-bit test.

| Isolated change | Provable response |
|---|---|
| Flip the [Flag tap](../../../Rule30/CouplerReedFlip.lean) at S | Erases every parse with the original head. Swaps the two results through S+976. |
| Assign the two Fuse contacts at S | All 16 combinations of old and new operands give the reassigned result through S+978. |
| Raise site 29 on quiet Fuse at S+2 | First report at S+978. |
| Clear site 8 on any Fuse input at S+43 | No reports through S+981. |

The unedited runs require no such changes. The finite bounds in the
last column apply only to the edited histories.

## Why no earlier match exists

The preparation interval contains a blank, a shifted reference and
an uncontrolled final transition. The first required high forces the
seven intermediate samples past the blank and into the reference or
later. If an alarm ended before S+13, even its last intermediate
sample would have to precede the uncontrolled transition. Their seven
values exclude all 40 possible nonstation columns, in all 13 phases.

Consequently both final samples lie on or after S. While the seventh
station is intact, it repeats every 13 ticks. The final high-to-low
comparison first succeeds on the [clock failure](../../../Rule30/CouplerReedClock.lean)
following the packet. It never succeeds on the quiet branch.

## Verification and scope

```sh
lake build Rule30.CouplerReedCausal Rule30.CouplerReedFlip
python3 -m unittest discover -s tests -p test_coupler_reed.py
```

[Python replay](coupler_reed.py) checks finite contact cones. The
tests also enumerate the possible choices of six samples from a
single 13-tick reference period. Every such choice has a false match
on some nonstation column and phase. That finite observation concerns
the reference exclusion step alone.

The fixed receiver is independent of n. The sender still needs one
prepared opportunity tied to the input family. A general unknown-time
sender for arbitrary cyclic tag programs remains open.
