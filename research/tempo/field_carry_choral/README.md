# A stationary clock that first misses after the tag mark

`Carry.Choral` uses the productive 32-phase tag table from Chime,
the word `Peal.deck w` and the literal initial tape `Recur.Tag.input (Peal.deck w)`.
Each turn lasts 149221 ordinary elementary Rule 30 ticks. The first 7514
ticks now carry 442 repeats of the 17-bit Pine tone. The physical reader
follows this preparation. A selector arriving at site 0 is preserved
through the tone, and its XNOR with the next literal operand controls the
next selector. All these claims concern one orbit without edits.

## Readouts

The clock cell is site −7834. Compare it at every tick from 447663
onward with its own value 447663 ticks earlier. There is no phase
selection. It agrees forever on every all-zero word, including the empty
word. With the first one of `w` at zero-based position `n`, write
`C = 447663*n + 754720`. Theorems `Choral.dates`, `combined`, `complete`
and `encoded` give the following exact dates for the same installation.

| Event | Command or tick |
| --- | --- |
| First marked command of the literal cyclic tag system | `288*w.length + 473 + 64*n` |
| Corresponding physical joint-high reply at −8580 | `C` |
| First missing beat at −7834 | `C + 101` |
| First completed Oak word-pair report at −8720 | `C + 31904` |

These two external observations require only the indicated bits and
finite history. They have no feedback into the computation. A single
pair of periodic exterior words works across all inputs. Existence
of the western period is proved, with the same qualification about
obtaining a small witness as in Peal. At any chosen margin `d` there are
`(Peal.deck w).length+1+d` preserved pairs, including the recurring live
suffix. The uncut row `programRow w` realizes all pairs and all reports.
For the common-exterior row the statements cover first events and the
specified horizon, with an infinite guarantee on every silent input.

## Why agreement holds between tests

`Choral.Has` strengthens the known strip with one flag. A set flag says
that at least one of the next two cells is high. This may infer one
additional bit after a high boundary cell, and a low boundary can
retain or regenerate the flag. The theorem `Has.next` checks the rule
for arbitrary exterior bits. Kernel computations `checked` and `enough`
cover both selectors and both operands. The guaranteed prefix of length
at least 5000 just after priming, together with the fixed lower stock
and patch, reaches beyond the probe after 8920 ticks of the drive.
The frontier, including one unit of credit for the flag, can only lose
ground. The endpoint bound therefore covers every earlier tick. The
stock and shield lemmas cover all later ticks until the next return.
This proves column equality between rows with common selector and
common unread western program. Three returns reconstitute those
conditions on the silent orbit, starting at tick zero.

The leading edge of the first different primer is at
`−149221*(3*n+5)−16550`. Its rightmost disagreement travels exactly
one site per tick and reaches the clock after the live mark. **Timing
does not establish that the mark causes this first loss.** The leading
edge originates in the installed operand, and the mark itself is 746
sites from the clock. The returning selector and Oak reports use the
actual two-contact result. The literal tag family still recognizes the
regular condition that the input contains a one.

## Independent replay

Run `python -m research compass_bell_crest_tempo_field_carry_choral 1` with the
fast tools built. The installer reads the literal operands and constructs
the relevant finite cone. A separate tag run checks the live sequence.
The code samples both stationary columns on every tick, reads the
physical selectors and both jobs, checks the outbound guards, and
searches for both reports without any supplied dates. `--extra d` adds
more tests. Optional `--edit 5 1 0` and `--edit 5 0 1` on word `0` are
separate diagnostics that toggle one sampled raw tap after observing it.
