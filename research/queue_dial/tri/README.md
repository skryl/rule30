# A majority gate on three generated Queue symbols

Three bits from one live Queue word occupy the three physical inputs of
a Canal majority gate. They are the head, its sixth symbol and its ninth
symbol. The other six symbols were also appended during the run. A
stationary reader watches **site zero on every tick**. Three consecutive
zeros occur exactly on the four inputs for which the source eventually
empties. The other four inputs enter productive cycles, and their
receivers stay silent forever.

[Dial Vote](../vote/README.md) supplies one generated head after
unboundedly many prior writes. Here all three contacts are generated
and the strobe period is fixed. This circuit is restricted to eight
inputs and one prepared command. Its contact predicts eventual
exhaustion while the tape is still live. It does not recognize the
instant of exhaustion or provide a general halt signal.

## Cyclic tag execution

Use the cyclic table `(0, 1, 1111, 0, 1, 01, 1, 0, 0)`.
For independent bits a, b and c, start with `!c c 1 b !b 1 !a a`,
where ! complements a bit. Commands 0 and 1 together append c.
Command 2 appends 1111. Commands 3 and 4 append !b between them,
command 5 appends 01, and commands 6 and 7 append !a. Thus launch
8 sees exactly `c 1111 !b 01 !a`.

| abc | Word at 8 | Physical tick at 8 | Source outcome |
| --- | --- | ---: | --- |
| 000 | 011111011 | 102,027,120 | Period 18 |
| 001 | 111111011 | 102,133,200 | Period 18 |
| 010 | 011110011 | 98,622,576 | Period 18 |
| 011 | 111110011 | 98,728,656 | Empty at 117 |
| 100 | 011111010 | 74,737,520 | Period 18 |
| 101 | 111111010 | 74,843,600 | Empty at 74 |
| 110 | 011110010 | 71,332,976 | Empty at 118 |
| 111 | 111110010 | 71,439,056 | Empty at 91 |

Lean checks emptiness by 118 on the positive inputs, and equality
of the nonempty configurations at 96 and 114 on the others. Exact
first empty commands in the table come from direct enumeration.
The general Binary transition invariant holds at every live launch.

## Three physical contacts

Set M = 102,133,200, N = M + 15 and d = 41N. At the contact,
use the phase-11 Canal through d. At d + 1 install the 81-bit
word `0x1afb7af72e863e6e22f16` in little-endian order and xor
the three input bits into offsets 23, 29 and 40. All higher cells
are zero. The table starts at d + 71 and has moving period 16.

| Input | Symbol index from zero | Queue rank | Physical site | Value |
| --- | ---: | ---: | --- | --- |
| a | 8 | 17 | d + 24 | !a |
| b | 5 | 14 | d + 30 | !b |
| c | 0 | 9 | d + 41 | c |

On each suffix starting at its contact, the moving map after
16 × 2^rank ticks changes exactly the lowest bit. The odd multiplier
13 preserves all three tap locations at period 208. The Queue parser
forces these values on **every** row it accepts for that launch.
Replacing one vote on a diagnostic copy gives the complete alternate
contact row. The same receiver then gives the alternate decision,
including any three-sample windows straddling the edit.

Rewind the contact row M ticks with zero exterior on the right,
then advance by 208 × (131200a + 16368b + 510(1−c)). This places
the contact at the live launch date in the table. The encoder reads
three literal input bits and uses this fixed affine timing formula.
It uses no source halt test. All eight initial patches fit the same
4,187,461,896-cell interval between fixed periodic backgrounds.

## Autonomous output

An affirmative vote first produces 01 at d after 156 ticks.
After 285 ticks the station at d − 41 carries the standard
`0xADB` packet. Every further 41 cells cost another 129 ticks.
The receiver's first 000 ends exactly 157 + 129N ticks after contact.
The four negatives enter a closed safe set by 353 ticks. The proof
covers every earlier tick from initialization and the infinite
continuations. The receiver needs no phase or deadline.

## Verification

* [Source and timing](../../../Rule30/QueueDialTri.lean),
  [ray certificates](../../../Rule30/QueueDialTriFilm.lean),
  [sender](../../../Rule30/QueueDialTriContact.lean)
* [Clock](../../../Rule30/QueueDialTriClock.lean),
  [stationary readout](../../../Rule30/QueueDialTriSignal.lean),
  [finite patch](../../../Rule30/QueueDialTriEncoding.lean)
* [Launch and parser](../../../Rule30/QueueDialTriResult.lean),
  [diagnostic copies](../../../Rule30/QueueDialTriEdit.lean)

```sh
lake build Rule30.QueueDialTriEdit
python3 -m research queue_dial_tri
python3 -m unittest discover -s tests -p 'test_queue_dial_tri.py'
```

Python checks the source, packed ray differences and ordinary local
evolution from the contact. The long rewind, propagation and all-time
guarantees are proved in Lean. The next open step is to arrange such a
gate at a source-selected command without preparing its date and its
three input cells in advance.
