# A stationary one-cell timer for the eight-rule Queue

[Track Clock](../../track/clock/README.md) identifies halting by the spacing of
unlabelled command pulses. The meter implements its modulo-seven
comparison inside Rule 30. One western program works for all inputs.
The program has a periodic western exterior and a blank eastern exterior.

There is still an external connection. At each command date, an experiment
clears **one normally high cell at site −3**. Between contacts, every
site follows ordinary Rule 30. The command dates still come from
[Walker](../spur/README.md) on the Queue orbit. No autonomous wire
from that orbit to the meter is known.

## What to watch

The timer returns to the same sites every 524,288 ticks. At a return
the cell at +6 is high exactly when the time since the last pulse,
in ordinary ticks modulo seven, belongs to {0, 1, 2, 4}. Clearing the
pin starts the next interval regardless of that answer. No phase or
payload value is written into the meter.

One tick after a return, examine sites −2 and −1 in that order.

| Pin cleared | Previous gap accepted | Two cells |
| --- | --- | --- |
| No | No | 11 |
| No | Yes | 10 |
| Yes | No | 01 |
| Yes | Yes | 00 |

Ignore the first pulse, which just synchronizes the timer. Number the
gaps from zero. The pair following pulse `j+1` answers gap `j`.
[Lean proves](../../../Rule30/ForwardLoomB75MeterTrack.lean) that three 00 answers
for gaps `j`, `j+10`, `j+20` somewhere in the supplied sequence are
equivalent to halting for the fixed eight-rule interpreter. The repeating
interpreter also works starting at any command, with successful triples
recurring every forty gaps once the halt signal settles. In particular,
arbitrarily late trials of sixty consecutive gaps suffice.

The triple test still uses an observer. The pair is justified one tick
after **aligned returns**. The proof excludes false positives at aligned
returns without an edit. It makes no uniqueness claim at intermediate
ticks. A stationary all-tick alarm would also need the combination of the
three answers and an autonomous source of the edits.

## How the reset works

A [Holly Nine](../../hidden_tile/holly_nine_return/README.md) packet carries one of
seven successive phases.

| Returns since pulse mod 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Stored phase | 5 | 7 | 4 | 3 | 1 | 0 | 6 |
| Site +6 | 1 | 1 | 1 | 0 | 1 | 0 | 0 |

The low-to-high sites −19 through −1 hold integer 120629, least
significant bit first. Clearing −3 changes it to 55093. After this
command and four spins, the quiet branches have distinct phases
`2, 6, 4, 8, 3, 5, 0`. Every pulse branch has phase 2. Both options
restore the same whole western continuation in 65 ticks, independent
of the eastern suffix. [Chart](../../../Rule30/ForwardLoomB75MeterChart.lean)
checks finite certificates and [Pin](../../../Rule30/ForwardLoomB75MeterPin.lean)
proves this single-cell change preserves all future controls.

The first launch uses this five-command prefix. Thirty launches of opcode
1 follow, then 5, 4 and 1. A final launch of opcode 5 gains 1,291 extra
spins and a depth increase from 1,031 to 8,777. The increase cancels
their spatial shift. The total time is

```text
34 × 12,287 + 106,530 = 524,288 = 2^19.
```

Each return advances the quiet phase once. A pulse always leaves phase
7, the slot representing one elapsed return. The period is 2 modulo 7,
and multiplying by 2 permutes the accepted residues. All actual Walker
dates for both families are divisible by this return period.

[Launch](../../../Rule30/ForwardLoomB75MeterLaunch.lean) and
[Program](../../../Rule30/ForwardLoomB75MeterProgram.lean) prove the timing and
motion. [Supply](../../../Rule30/ForwardLoomB75MeterSupply.lean) closes the
infinite program on a periodic exterior.
[Compare](../../../Rule30/ForwardLoomB75MeterCompare.lean) and
[Pulse](../../../Rule30/ForwardLoomB75MeterPulse.lean) cover every strictly
increasing sequence of aligned pulses, including arbitrarily long waits.

## Raw replay

```sh
make orbit_fast preload_fast
python -m research forward_loom_b75_meter 11 --start 3
python -m unittest discover -s tests -p test_forward_loom_b75_meter.py
```

Each digit supplies one return interval. A 1 clears the pin at the
start, and a 0 lets the circuit run untouched. The example starts
with a rejected slot, sees 01 after the first edit and 00 after the
next one. The two intervals simulate 1,048,576 ticks on the same row.
The finite western cone is compiled independently of the edits.
Runtime grows approximately quadratically with the number of digits.
