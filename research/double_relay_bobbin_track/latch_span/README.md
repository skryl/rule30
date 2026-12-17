# Three highs in one phase modulo seven

On the eight-rule [Latch](../latch/README.md), extend
appendants 2 and 3 by sixteen zeros each. Extend every initial X record
by the same sixteen zeros. Keep every other appendant unchanged.

**Send a pulse only when Walker reads a high.** Three consecutive
pulses with equal arrival times modulo seven certify halting. Every
halting input produces such triples arbitrarily late. When the common
delay is a multiple of seven, all three residues can be required to be
**5** on either the original prepared Queue or the
[literal finite seed](../../track/origin/README.md). This works from a cold start
at any time. No initial pulse pair for calibration is necessary.

[Span.script](../../../Rule30/DoubleRelayBobbinTrackLatchSpanResult.lean)
and `Span.scriptLock` give the equivalences on one fixed program for
all compiled two-counter tables and inputs. `Span.persists` quantifies
over the observation start time. These are theorems about the high
stream read on actual Rule 30 orbits by the **external Walker**.
Walker still performs every query, including lows, with growing
resources. The theorems assume delivery of every high in order with a
common delay. They provide neither an autonomous stationary sender nor
a guarantee under pulse losses.

## Why padding changes the test

With P the original payload, the appendant lengths become

```
phase      0   1   2   3   4         5   6   7
length    12  12  24  24  12  8|P|+12   0   0
weight     1   1   0   0   1         5   0   0
```

For Script, P has 12,885,098,495 bits and the eight appendants total
103,080,788,056 bits. The longest appendant and the panel period remain
unchanged. Initial bit b now gives a 24-bit word with a single one at
zero-based index b.

[Span.retained](../../../Rule30/DoubleRelayBobbinTrackLatchSpanStep.lean)
tracks every original command i at its new command number. Insert
sixteen low commands after a high with i mod 4 in {0,1}. Those
commands only consume zeros and return to the prior phase modulo
eight. At each matched command, the whole current tape is the old
tape stretched according to the same rule starting at i. This includes
the bits produced during execution. The
[read correspondence](../../../Rule30/DoubleRelayBobbinTrackLatchSpanRead.lean)
preserves consecutive highs, and no new command sees an empty queue.

Write B for the octal Queue body, with digit 4 for low and 6 for high.
Since 8 is one modulo seven, the body of each padded X record has
residue zero (23 × 4 + 6 = 98). The weight row above gives B modulo
seven for payload length three modulo seven, including Script.
[Span.date](../../../Rule30/DoubleRelayBobbinTrackLatchSpanMass.lean) computes
the Walker read residue at every command before the transport delay.

| Installation | Read time mod 7 for remaining tape u |
| --- | --- |
| Prepared Queue | 5 + 4 B(u) |
| Literal input | 5 + B(u) |

Between consecutive highs of original distance g starting in phase p,
the new distance G is g + 16 for p mod 4 in {0,1} and g otherwise.
The change in B modulo seven is

```
1 + weight[p] + 3 (G − 1).
```

The [legal original gaps](../../../Rule30/DoubleRelayBobbinTrackLatchAdjacent.lean)
lie in 6 through 14. Gap 6 requires p mod 4 = 2. For p mod 4 in {0,1},
g + (p mod 2) lies in 8 through 11 or equals 14 with p ≥ 4.
[Span.ten](../../../Rule30/DoubleRelayBobbinTrackLatchSpanGap.lean) checks that
zero change forces g = 10. Two consecutive zero changes give highs
at i, i+10 and i+20 in the original run, the Latch certificate.

Conversely, the terminal singleton has high offsets 0, 10, 20, 34
in its 40 original commands. The stretched offsets are 0, 26, 36, 66
in 72 commands. The first three have residue five on both clocks.
The fourth has residue four on the prepared clock and three on the
literal clock. This is a command cycle. The actual time gaps grow.

## Small replay

```sh
python3 -m research double_relay_bobbin_track_latch_span --word 00000 --literal --delay 16777215
python3 -m research double_relay_bobbin_track_latch_span --word 00100
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_span.py'
```

These use P = 010 and the [two five-bit examples](../../../Rule30/DoubleRelayBobbinTrackLatchPair.lean).
Through command 600 the first run confirms on high indices 21, 22,
26 and 30 (counting from zero). The second never latches. Its highs
9 and 10 both have residue five, so dropping the third pulse from
the fixed-phase test would give a false alarm. The replay computes
exact high times with the Queue ledger. It does not simulate the
astronomical tick counts directly.

For the unmodified program, see the [four-high test and fourteen-state
listener](../latch_bell_monitor/README.md).
