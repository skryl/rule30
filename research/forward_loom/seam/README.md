# Seam breaks the beat at one fixed site

For every binary word `w`, site **0** stays high on every odd tick until
a generated pair makes the cyclic tag system issue **11**. On that
command, three physical observations agree.

* The first spatial **01** at sites 0 and 1 appears together with
  **11** at sites 3 and 4.
* Site 0 goes low on the following odd tick. This is its first missed
  beat.
* The same two ticks are the first consecutive zeros at site 0. Looking
  for **00** on this one time trace needs no phase, frame or length.

A run without the mark is live forever. Its tape never empties and the
station keeps issuing **0001**. The marked command is a halt convention
on a real append. The result does not use tape exhaustion.

## The source and the physical input

The fixed cyclic table in phase order is **(01, 11, 00, 0001)**.
Replace each bit `b` of `w` by `b010` and append `1000`. Begin at phase 0.
Each group of four original commands issues an optional 01 on its
first bit and a compulsory 00 on its third bit. The last group issues
only 01. No original command issues 11.

The next sweep receives the generated pairs in order. The first
command of each pair reads a zero. The second reads either zero
(no issue), or one (issue 11 at phase 1, issue 0001 at phase 3).
Every 0001 joins the back of the queue behind the remaining pairs.
If the last 01 issues 0001, phase 0 returns. The queue then consists
of one or more copies of 0001. Each subsequent four commands consume
one copy and append one copy.

The installer takes only `w`. The right half from site 1 is 106 in
binary with low site first. Each bit of `w`, followed by one final 1,
selects this 20-tick template in the western strip.

```text
0111 b111 0111 0111 0111
```

[WatchMachine](../../../Rule30/WatchMachine.lean) supplies a finite inverse
Rule 30 encoding on the period-155 left background. The variable patch
begins at site `1 − 310 (|w|+1)`. Its extent depends only on length.
No selected phase, prefix count, occupied position, issue date or
alarm bit goes into it. Changing one free bit changes one temporal
symbol. The inverse encoding may change multiple initial sites.
All subsequent ticks use unmodified Rule 30.

## What moves through the station

Take any reached frame i, numbered from zero. Let n be the number of
earlier optional pairs present. At tick T = 20i+4 the phase bit
q at site 2 is the parity of i+n. The exact source queue at command
`4 (|w|+1) + 2 (i+n)` is the remaining generated train followed by n
copies of 0001. The unbounded integer n is used in the proof. Only
its contribution to parity is needed by the station.

At T−1, sites −1 and 0 hold the complement of b and a one. At T,
sites 1 and 0 in this order contain 01 for a valid optional pair or
00 for a vacancy. Site 0 itself carries validity. At T+1, site 1
holds b XOR q. At T+16 the station produces the following local data.

| b | q | Optional commands used | Result at T+16 |
|---|---|---|---|
| 0 | either | 0 | Sites 0 and 1 low. Site 2 retains q. |
| 1 | 1 | 2 | Sites 0 through 3 hold 0001. Site 2 is low. |
| 1 | 0 | 2 | Sites 0 and 1 hold 01. Sites 3 and 4 hold 11. |

After either nonreporting free frame, four ticks process the
compulsory 00. This pair consumes two more commands and reverses the
phase bit. The last frame has no compulsory pair. If it is ordinary,
the local 0001 recurs every ten ticks. Clearing site 3 at any such
return changes the next 0001 to 0010. No earlier 01 appears in that
ten-tick interval.

The station carries out the conditional writes on the generated
pairs. The western encoding fuses the raw-to-pair transfer with
arrival at the station. This is a restricted source family, with a
finite-state test for the marked command. There is no separate
earlier physical sweep of all raw commands, or independently
addressable storage here for every waiting identical 0001. A general
cyclic tag queue and Rule 30 universality remain open.

## Earlier actions can suppress a later mark

Take `w = 0 1^k 0 1 1^l` for any k and l. There are k ordinary 0001
writes before the first marked write. It occurs at source command
`8k + 4l + 21` and tick `20k + 60`. Holding k+l fixed varies the date
at fixed geometry.

At site 1 the values at ticks `20k + 25` and `20k + 45` are both
high. Clear either one in a separate experiment. The entire row
then equals the corresponding row for the input with the middle 01
changed to 11 or 00 respectively. The former edit fills a vacancy and
changes the later phase. The latter removes the item. Every odd beat
survives forever in either experiment.

## Check the result

[ForwardLoomSeamResult](../../../Rule30/ForwardLoomSeamResult.lean) imports the
whole proof. The main results in `Rule30.ForwardLoom.Seam` are
`witness`, `oscillator`, `active_tail`, `Prefix.delivery`, `Prefix.edit`,
`Prefix.ordinary`, `Prefix.reserved`, `earlier_write`, `sends`,
`veto`, `keep` and `controls`.

```sh
python -m research forward_loom_seam 011011
python -m research forward_loom_seam 011011 --edit 3
python -m research forward_loom_seam 011011 --edit 4
python -m unittest test_forward_loom_seam
```

The first run issues 11 at command 41, gives 01 at tick 100, and
misses tick 101. The other two runs enter the live cycle with six and
four copies respectively. The Python replay evolves raw dependency
cones and checks against a separate cyclic tag simulation. The
all-time statements follow from the Lean proofs.
