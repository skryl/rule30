# Repeated comparisons with an independent archive and clock

[Dial](../../../Rule30/CompassBellCrestDial.lean) combines the
[stationary XOR receiver](../xor/README.md) with a finite
passive reader. Supply a nonempty list of k binary comparisons
and an arbitrary m-bit word. Install one Rule 30 patch with
left period 155 and right period 2. Watch `01` at sites 0 and 1
on every ordinary tick.

If the first unequal operands are at zero-based index d, the
first alarm occurs at **400d + 301**. If there is no such pair,
the alarm never occurs. The detector needs no age or program
length. The list of comparisons is finite and decided at installation.

## Two operands and their output

Let d be any index in the list with all earlier pairs equal.
Write a and b for the operands there. At tick 400d + 300 − 4b,
sites 2 and −1 display a and b respectively. At tick 400d + 300
site 2 holds their XOR. [DialCone](../../../Rule30/CompassBellCrestDialCone.lean)
proves these statements for the ordinary orbit with arbitrary
archived data. [DialSignal](../../../Rule30/CompassBellCrestDialSignal.lean)
checks every possible first alarm.

The left controller uses the XOR gate with duration four,
as in the earlier comparison construction. The initial register
is now 53, starting site 2 high. All lower bits of this register
are locked. A gate first resets, so on a miss site 2 returns to
zero, regardless of the initial one.

For any unclipped comparison list the left part has 6200k + 930
sites ending at 0. Sites 1 through 13 hold `53 << 1`, low bit
first. At site 14 begin writing `x1` per archive bit x, followed
by `00` and a repeating `10` tail. The total finite patch length
is **945 + 6200k + 2m**. The [installation](../../../Rule30/CompassBellCrestDialMount.lean)
handles all binary archives, even empty ones. Each finite
observation lies in a cone agreeing with a finite locked word,
so the alternating exterior preserves the receiver theorems.

## A readable clock after exhaustion

At every live checkpoint 400d, meaning there has been no mismatch
at any index less than d, site 2 equals one precisely for d = 0.
[DialBase](../../../Rule30/CompassBellCrestDialBase.lean) checks this also
after the finite control tape is exhausted. The last 60-tick
probe enters a stable 10-tick cycle of allowed prefixes, all with
site 2 low. Thus even an infinite silent run keeps the age test.

A [finite readout](../../../Rule30/CompassBellCrestDialRead.lean) takes a
symmetric window at a live checkpoint. If site 2 is low, undo
400 ticks using [Scope's inverse steps](../crest_scope/README.md).
Stop at a high site 2, then read the self-delimited archive.
Each accepted inverse step proves correctness of the retained
bits. A short read returns the right answer or asks for a wider
window. Radius 16 + 2m + 2000d suffices to recover the exact
word and d. The readout can continue indefinitely after the last
comparison without receiving the initial tape, program or age.

[Dial.System.construction](../../../Rule30/CompassBellCrestDial.lean)
turns any such finite sequence of tests into a complete
generation-by-generation construction, given two additional
proofs. Each pair must compare equal precisely on a silent pass
up to the first report, with missing entries treated as zero
pairs. The external reader must convert the original input and
pass number into the actual padded frame at every live checkpoint.
Only the stationary pair decides whether to stop.

## Replay

```sh
lake build Rule30.CompassBellCrestDial
python -m research compass_bell_crest_dial 101 100 --depth 2 --backend python
python -m research compass_bell_crest_dial 011 011 --depth 6 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_dial.py
```

The first example reports at tick 1,101. The second reads back
the archive at all seven tested checkpoints, including three
after the end of the three comparisons. The Python replay checks
a finite prefix. Permanent silence and arbitrarily late reads
follow from the Lean proofs.
