# Repeated whole-tape regeneration and one stationary alarm

A single fixed **01 at sites 0 and 1** works for every finite label
and every number of complete regenerative passes. The cyclic tag
program is `(10, 0)`. A label with even parity eventually exhausts
the tape and then raises the alarm. With odd parity the machine
rewrites forever, and the alarm stays silent at every ordinary tick.

The [moving masks](../braid/README.md) needed increasing width.
Here the detector always reads the same two physical cells from
initialization. This construction uses the [Frontier parity
transmitter](../../queue_veto/front/README.md), including its prepared delay.
The unbounded count of whole passes and the label width can vary
independently. For example, use the number of bits following the
first bit as the number of added passes.

## How the source regenerates

Normalize an empty label to `0`. Call its first bit b and its
remaining n bits w. Convert each bit p to `0p00`. Insert a bridge
between two lists of converted bits.

1. Convert w.
2. Insert `100100` for b=1 or `010010` for b=0.
3. Convert the complement of w followed by n+1 ones.

This gives layer zero. To form another layer, read the old word in
tokens `0` and `10`, replacing each `0` by `0100` and each `10` by
`10`. Either replacement, processed at phase zero, emits the original
token and returns to phase zero. Every added layer therefore consumes
its whole input and writes the previous layer from scratch. All words
at each depth have the same length and number of ones for a given n.

Let m be the sum of all layer lengths plus 2n+4. Start with
15m+16 zeros followed by the outer layer. These zeros are an even
prefix. No parity calculation enters this compiler.

After the added passes and layer zero, the tape is

```text
0^r  b !b  0^(2n+2−r)
```

where r is the number of ones in w. The only high now fires in
phase zero for odd parity and phase one for even parity. At command
K = 16m+16 the resulting tape is `10` or `0`, respectively. The
former returns every two commands. The latter empties in one.

## The same ordinary Rule 30 orbit

Pad the label with trailing zeros so the suffix after b has length
m. Use the Frontier layout for that label. The new initial source
word has strictly greater Binary age E than Frontier's word. Advance
the Frontier installation by this exact age difference before using
it as the new initial row. This is an effective but extremely expensive
finite preparation. The left background still has period 533 and
the east is blank. The program header, unit stride and rank locations
are preserved. The shift ends before the XOR cascade starts.

Write A = 2ᴷ. In the fixed placement, the timeline on the new row is

| Event | Ordinary tick |
| --- | --- |
| All passes through layer zero complete | strictly before the XOR cascade |
| Literal XOR cascade exposed | 7A − E − (9m+10) |
| Parity released west | 7A − E |
| Generated 0 read on the even branch | 7A − E |
| Empty command on the even branch | 10A − E |
| Generated 10 read on the odd branch | 13A − E |
| Contact on either branch | 15A − E |
| First 01 on the even branch | 15A − E + 72 + 129·18A |

Every real command has its Binary parse and unique move on that
orbit. The actual head tap at rank K+1 carries the parity bit on
both branches. A one-cell diagnostic edit there excludes every
parse with the old head. On the direct placement it reverses the
contact bit on that moving ray. On the fixed placement an edit
of the separate westbound signal **anywhere from release through
contact** reverses the full all-time detector verdict. None of
the ordinary executions uses an edit.

## Scope and checks

This recognizes one predictable parity family. The physical XOR
cascade evaluates the same input in parallel, after regeneration.
The encoder knows K and the two possible terminal words, and
reserves one contact using the initial tape age. A proof for
unknown halting commands or an autonomous general-purpose queue
sender remains open.

* [Valid layers](../../../Rule30/QueueDialFold.lean) and [source](../../../Rule30/QueueDialFoldSource.lean)
* [Age shift](../../../Rule30/QueueDialFoldAge.lean), [clock](../../../Rule30/QueueDialFoldClock.lean) and [installation](../../../Rule30/QueueDialFoldEncode.lean)
* [Alarm](../../../Rule30/QueueDialFoldAlarm.lean), [activation order](../../../Rule30/QueueDialFoldBridge.lean) and [edits](../../../Rule30/QueueDialFoldEdit.lean)
* [Simulation](../../../Rule30/QueueDialFoldSimulation.lean) and [result](../../../Rule30/QueueDialFoldResult.lean)

```sh
lake build Rule30.QueueDialFoldResult
python3 -m unittest discover -s tests -p test_queue_dial_fold.py
python3 -m research queue_dial_fold
```

The replay steps the actual cyclic tag source and reconstructs
the physical cascade. It uses a checked cycle of a closed 360-bit
left-moving strip to compute the contact suffix. A shortened
two-link receiver tests the local signal and its veto. The full
installation and long return are Lean theorems. Even the smallest
member has K = 240.
