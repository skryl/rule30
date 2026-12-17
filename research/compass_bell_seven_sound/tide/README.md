# Tide puts all selected Queue contacts in one phase

For every marked cyclic tag program and input, a source mark is
equivalent to a guarded oscillator break at a genuine selected
command of [ordinary Queue](../../compass_queue/overview/README.md). The raw program reads
the input from its own physical instruction strip. Every selected
command has the **same time modulo 13**. A first mark gives the very
first authenticated break at a specified FIFO position, independently
of how long the unmarked computation took.

The test still follows the moving Queue and authenticates its route.
One western witness rejects a same-phase counterfeit on the actual
orbit. Other same-phase counterfeits survive, arbitrarily late, even
on an input that never marks.

## A phase-balanced sender

For program length L the initial raw tape is always
`0^(60L−3) 101`. Rule 60L−1 appends the whole encoded input. On
equal-length inputs only that appendant changes in the rule table,
and the initial Queue age and raw table shape agree. Subsequent
packets always have zero in their final position.

Each ordinary symbol b becomes `0^47 b0b 0^10`. Position 47 executes
the source rule. The second b contributes to the phase and has empty
production. A marked one appends the 60-bit flag

```
0110 0110 0110 0001100110011 0^35
```

Positions 1 and 2 of a flag each write another flag. All the other
ones of a flag have empty production.

Inspect raw command k = 60i+1, with address j = 3k. On every real
nonempty launch the remaining tape either starts with the last 59
bits of the flag or has at least 46 leading zeros, including during
startup. The Queue body of each complete packet vanishes modulo 13,
as does that of the bootstrap. In particular 8² = −1 modulo 13
balances the two ordinary data bits. At the selected command,
`launch j tape` has residue 4. The initial age has residue 1. The
elapsed Queue age n has residue 3 and physical time T = Pn has
residue 3P, for the period P of the installed clock.

## Both responses on the same sites

At this launch let q = tap(j+1)+T. The [Chorus](../chorus/README.md)
receiver samples four stationary cells q−16 through q−13 and six
guard bits at offsets −11, −8, −7, −4, −3, −1. It never reads q.
Tide adds one stationary cell at q−69. A report requires the Chorus
break and the auxiliary 13-clock starting at phase 1, with its
return bit inverted.

* A flag gives that report starting exactly at T. The panel turns
  through phases 12 to 11 and gives 0010 in place of 0011 at T+13.
* On an ordinary launch **every** report start from T through T+52
  is excluded. At T the Chorus guard and panel alone would imply
  a high head, impossible here. The auxiliary clock turns cleanly
  throughout T+14 through T+65. Each later candidate has at least
  one contradictory sample in this interval. The same four panel
  sites turn cleanly from T+39 through T+52, back in phase. No claim
  of a clean panel during the first 39 ticks is needed.

The construction presets 135 moving rays with both responses before
running the source. Consecutive selected commands are 180 levels
apart. A pointwise computable preparation covers all contacts, with
no periodicity guarantee on the left. Each finite prefix has a
periodic exterior. Neither construction asks when the source marks.

## Input, birth and delivery

`Source.loaded` identifies the input fetched from the ordinary
program cells and the exact next Queue launch. If the first marked
source configuration at step h has tape `1v`, the raw instruction
at 60L+60h+47 supplies the flag. The first authenticated report is
at packet i = L+h+1+|v|, hence at raw command 60i+1.

`Source.trip` proves this delivery. `Source.wire` identifies one
moving ray carrying the newly appended second flag bit at every
intermediate raw command through consumption. Flipping it once in
a diagnostic copy at its first storage date invalidates every high
parse at its FIFO depth, for arbitrary prefix and suffix, and vetoes
the arriving guarded pulse. The original installation uses no edits.

## A western discriminator and its limit

The earlier ten-bit Chorus counterfeit misses the common phase.
A harder counterfeit deletes the last eight zeros from the 59-bit
prefix. This 51-bit parse exists on the very same orbit, earlier
than the active launch and at its same phase. It gives the full
guarded pulse. At the two translated launch dates the rightmost
difference is on ray r = tap(j+155).

Fourteen further assignments starting at r and proceeding west
provide a return test at **the very same cell q−13** for each
trial. At delay D = tap(j+1)−13−r, at least 141, the real flag
supplies 14 samples in the original clock phase. Left permutivity
inverts the first of these samples for the counterfeit.
`Source.shortCopy` proves the distinction. D comes from the tap
locations and may vary between packets.

`Source.fakes` proves that complete flags followed by additional
flags occur at arbitrarily late unrelated ages on each equipped
ray. They match both the initial and delayed tests in phase.
Consequently `Source.detects` and `Source.detectsFinite` require
a ticket, a sequence of raw Queue moves from the initial row and
one more move available. This is an external reader. A stationary
unattended alarm for arbitrary source runs remains open.

## Checks

The Lean root is `Rule30/CompassBellApertureSevenSoundPortTideLate.lean`.
The replay checks literal raw instructions, Queue ages and the local
receiver cone. It does not simulate the full orbit at those ages.

```sh
python -m research compass_bell_aperture_seven_sound_tide --word 001 --packets 8
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_tide.py
```
