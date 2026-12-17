# Eight phases with a fresh nonlinear gate in every sweep

One fixed eight-rule cyclic tag program grows a nonempty input forever.
Starting with the third generated queue, **every subsequent queue**
contains a freshly written control and target. Erasing one high in that
binary queue reverses the target's later result. No gate count or time
limit enters the source.

On an unedited Rule 30 installation, two raw samples at the moving
Queue reader's command openings give the control bit and its later
effect. The opening and position are located externally. The one-high
erasure is a comparison of source configurations. A one-cell physical
edit at the origin and a stationary alarm remain open.

## Two independent four-letter tables

A letter z = (x,y) consists of two bits. A table specifies any finite
word W(z) of such letters and a toggle h(z). Start a sweep with a
carry q. At each letter, in order,

1. Emit W(z), XORing q with the first coordinate of **each** emitted
   letter.
2. Replace q by q XOR h(z).

The final carry starts the next sweep. Two independently chosen tables
may alternate. Both act on the same continuously updated queue.

For table number b in {0,1}, encode a letter (x,y) by a single one at
index 4x+2b+y of eight bits, counting from zero. A toggle uses four
zeros. The program entry at phase 4x+2b+y writes W(x,y) encoded for
table 1−b, followed by four zeros if h(x,y) is true. The first queue
encodes its letters followed by four zeros if its initial carry is true.

The four-zero gaps shift the reading phase between the two halves of
the program. An eight-bit letter preserves it. Thus the carry is a
property of the real queue and command phase. [Code](../../../Rule30/CyclicScanEightCode.lean)
and [Run](../../../Rule30/CyclicScanEightRun.lean) prove the entire resulting
binary queue and its phase at every boundary, and both directions of
exhaustion. In particular, a final queue containing only gaps empties
in the next sweep.

## Productive example

Use both tables identically. Set h(x,y) = x AND y. Emit

```
(x,y)  01  11
```

and append a fourth letter 00 if h is true, then apply the current
carry mask to all emitted letters. The literal cyclic tag entries are

```
0   001000000001000000000001
1   000100000001000000000001
2   100000000100000000000100
3   010000000100000000000100
4   000000100001000000000001
5   000000010001000000000001001000000000
6   000010000100000000000100
7   000001000100000000000100100000000000
```

On n letters containing k occurrences of 11, the next logical queue
has 3n+k letters and its binary representation occupies 24n+12k
cells. There are between n and 2n active controls in that next queue.
The second child records the carry, so one can recover the original
first child, decide whether the block has three or four letters, and
continue. The transformation is injective at every depth. Thus
independently chosen data remain distinguishable indefinitely.

For neighboring inputs (a,b),(c,d) with zero entering carry, the
first result is a AND b. The first child of the second letter is
((a AND b) XOR c, d). Its next gate therefore computes

```
((a AND b) XOR c) AND d
```

The two evaluations use consecutive generations. Every additional
input letter is allowed, and the second update uses a genuine generated
operand.

## Regeneration and the one-bit experiment

The middle two children of each letter are 01,11 or 11,01 according
to the entering carry. With at least two active controls somewhere in
the queue, some letter must be entered with carry one. Thus 11,01
occurs in its children. Every nonempty seed reaches this condition
for the third and all subsequent generated queues.

Take any such 11,01 pair with entering carry p. The first child of
the second letter has high bit NOT p and low bit one. Erase the single
binary high encoding the preceding 11. Its eight bits become two
four-zero gaps, so the phase and every other letter at this boundary
stay unchanged. Now the target child's high bit is p. Its next AND
result reverses. The new target lies earlier because the deleted
control wrote no children. Each reading uses the corresponding
descendant's location, with both offsets specified in the proof.

The external moving Queue reader on one ordinary Rule 30 orbit
samples a source command t at an authenticated opening u. For j = 3t,
the tick is u + P·skip(j,false), with P the fixed panel period. The
site is this tick plus the panel tap at j+1. No comparison orbit is
needed for the two positive readings. The productive example never
triggers the empty report and does not give a universal source theorem.

## Verification

`python3 -m research cyclic_scan_eight 3102 --sweeps 6` uses digits 0 through 3
for letters 00 through 11. The literal replay reads one binary command
at a time. It checks both the carry calculation and every emitted bit.

| Sweep | Command | Letters | Active | Erased index | Later bit, original / edited |
|---:|---:|---:|---:|---:|---|
| 0 | 0 | 4 | 1 | | |
| 1 | 32 | 13 | 6 | | |
| 2 | 140 | 45 | 18 | | |
| 3 | 524 | 153 | 61 | 11 | 1 / 0 |
| 4 | 1820 | 520 | 224 | 9 | 1 / 0 |
| 5 | 6224 | 1784 | 737 | 31 | 0 / 1 |
| 6 | 21392 | 6089 | 2504 | 21 | 0 / 1 |

`python3 -B -m unittest discover -s tests -p test_cyclic_scan_eight.py`
also checks arbitrary alternating tables, drainage, all neighboring
pairs, injection and repeated erasures.

The Lean namespace is `Rule30.CyclicScan.Coupled`.

- [Model](../../../Rule30/CyclicScanEightModel.lean), [Code](../../../Rule30/CyclicScanEightCode.lean)
  and [Run](../../../Rule30/CyclicScanEightRun.lean) give `generated`, `full` and `stops`.
- [Grow](../../../Rule30/CyclicScanEightGrow.lean) and [Keep](../../../Rule30/CyclicScanEightKeep.lean)
  give `Grow.growth`, `Grow.injective` and `Grow.dateStep`.
- [Tap](../../../Rule30/CyclicScanEightTap.lean), [Path](../../../Rule30/CyclicScanEightPath.lean)
  and [Live](../../../Rule30/CyclicScanEightLive.lean) give `Motion.detects`,
  `Grow.nonlinear`, `Grow.repeated` and `Grow.quiet`.
- [Edit](../../../Rule30/CyclicScanEightEdit.lean) and [Effect](../../../Rule30/CyclicScanEightEffect.lean)
  give `Holds.erase` and `Grow.intervention`.
