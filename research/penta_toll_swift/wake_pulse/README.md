# Repeated controlled toggles and a four-cell alarm

The same Rule 30 clocks that give the [three-bit countdown](../wake_third/README.md)
perform a repeated operation at **every depth**. Each consecutive
triple of doubled columns exhibits a controlled-controlled toggle
with fixed input and output polarities. One fixed local test sees
successive pulses on the target. Its answers alternate at a
growing number of returns.

Two limits matter. The gate truth tables occur across different
visits to states of one orbit. There is no proved instruction
sequence that chooses the controls or connects arbitrary gates.
The alarm also reports outside the gate visits. For the two-bit
seed below, the existence of a report means A OR B. It does not
recognize the halt of a universal program.

## An observer that uses only the date

On tick `t > 0` set `i = floor(log₂ t) − t`. At tick zero set
`i = 0`. At every tick use the same test.

- The bit at `i−2` is one.
- The bit at `i−1` is zero.
- The bits at `i` and `i−8` differ.

All three conditions must hold. The path depends on no input,
previous result, gate label or period. A report needs one current
row. The reader neither computes the gate nor sends anything back.

One seed starts on the repeating background `11100000` with
literals A and B at sites `8n+3` and `8n+5`, for `n ≥ 0`.

| A | B | First report | At n = 0 |
| --- | --- | --- | --- |
| 0 | 0 | Never | Never |
| 0 | 1 | `2^(8n+8) + 1` | 257 |
| 1 | 0 | `2^(8n+16) + 1` | 65,537 |
| 1 | 1 | `2^(8n+16) + 1` | 65,537 |

Both positive branches have reports and silent ticks arbitrarily
late. For input `01` at `n = 0`, tick 2,049 also reports on column
11, outside the doubled stores. This illustrates the scope of the
gate interpretation. The path covers every column, including those
between stores.

## What the pulse does

Write `j = site + t − D`, where D is the initial translation.
After settlement each doubled column J has a zero at `J−1`.
On the next tick its raw bit is the old bit XOR the pulse at
`J−2`. Its previous value is copied in complemented form to
`J+2`. These are ordinary Rule 30 updates.

The comparison removes just one high pulse at `J−2`. The bit
at J is initially unchanged. One tick after the deletion, J
differs and `J−1` becomes high. From the second tick onward,
the two descendants differ at J exactly when the original
pre-pulse value at J was one. This holds indefinitely.

Number doubled stores starting at zero. At store `r`, let
`p = 5·2^r`. The drive and reference both repeat after p
ticks. The stored digit flips. During the interval starting at
`S = 2^(D+J)` and ending just before `2S`, the path stays
on this store. Within the first `2p` ticks it sees both an
upward and a downward write.

For either selected write, take its date `t`. At `t+mp` the
alarm alternates through at least `m = r+7`. In the separate
comparison run it switches every answer for `2 ≤ m ≤ r+6`
if the pulse wrote zero, and preserves each answer if it wrote
one. No pulse is removed in the real run.

## The gate on three consecutive stores

Take stores `r, r+1, r+2`. Write their present bits as A, B, C.
Their half-periods are `p, 2p, 4p`. In every p-tick interval
after settlement there is a starting phase where four target
drive samples spaced p ticks apart have odd parity. Otherwise
the XOR of four successive target samples would stay constant
even as its first component was replaced by its complement.

Those four dates visit all four pairs A,B. An odd Boolean
table on two bits has a unique exceptional pair. There are
therefore fixed polarities `u, v, w` at this phase such that
the **raw drive** equals

```
((A XOR u) AND (B XOR v)) XOR w
```

The updated target is C XOR that drive. The complemented
copies of A and B appear on the same next row. Every possible
triple appears within eight samples. Any additional finite
assignment above the three stores occurs arbitrarily late on
the same progression. The gate phase and polarity labels are
used to state the proof. The alarm never selects them.

## Replay

```sh
python3 -m research penta_toll_swift_wake_pulse --bits 11
python3 -m research penta_toll_swift_wake_pulse --bits 11 --phase 1
python3 -m research penta_toll_swift_wake_pulse --bits 01 --shift 16847632
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_pulse.py' -v
```

The replay uses the arithmetic seed with literals B,C from the
[three-bit countdown](../wake_third/README.md), and the same
three certified stores at 91, 114 and 842463. It shows both
possible free upper phases E unless one is specified. Given a
direct run log from the countdown, `--from-run /tmp/rule30-third.log`
uses the measured phase. Large dates are reduced modulo forty
for this verification using the three proved periods. This is
separate from the four-site test.

For B,C,E equal to one with no translation, the first selected
upper drive has polarities `0, 0, 1`. At offsets
`2, 7, 12, 17, 22, 27, 32, 37` from the start of the upper visit,
the eight inputs are `111, 010, 100, 000, 110, 011, 101, 001`.
The target receives NAND of the two lower bits and toggles on
a high drive. Deleting the falling pulse at offset five changes
the sampled alarm sequence `010101010` to `001010101`.

## Proof map

- [Pulse arrival](../../../Rule30/PentaTollSwiftWakePulse.lean),
  [permanent memory](../../../Rule30/PentaTollSwiftWakePulseMemory.lean)
  and [digit copies](../../../Rule30/PentaTollSwiftWakePulseRail.lean)
  give the physical operations and the two deletion cases.
- [Parity](../../../Rule30/PentaTollSwiftWakePulseFour.lean)
  and [gate](../../../Rule30/PentaTollSwiftWakePulseGate.lean)
  give the truth table and every finite higher assignment.
- [Time budget](../../../Rule30/PentaTollSwiftWakePulseBudget.lean),
  [path](../../../Rule30/PentaTollSwiftWakePulsePath.lean) and
  [eight input cases](../../../Rule30/PentaTollSwiftWakePulseTable.lean)
  put all eight cases inside one visit to the target.
- [Alternation](../../../Rule30/PentaTollSwiftWakePulseBeat.lean),
  [physical comparison](../../../Rule30/PentaTollSwiftWakePulseResponse.lean)
  and [repeated returns](../../../Rule30/PentaTollSwiftWakePulseRun.lean)
  prove the alarm effect for arbitrarily many repetitions.
- [First date](../../../Rule30/PentaTollSwiftWakePulseFirst.lean)
  and [combined result](../../../Rule30/PentaTollSwiftWakePulseResult.lean)
  give the exact two-literal classification and put this alarm
  and the stationary countdown alarm on the same arithmetic row.
