# Eight physical register states in Rule 30

Octave carries one of eight values between command slots. Any function
from these eight values to themselves has a fixed-width implementation.
Four results use this register.

- [Three counter instructions](../../../Rule30/LampStopOctaveBinaryAlarm.lean)
  run on two arbitrarily long binary words, one copy of each. A fixed
  stationary detector reports whether the source has stopped by then.
- [Repeated register transitions](../../../Rule30/LampStopOctaveFeedback.lean)
  execute indefinitely on periodic stock. Eight moving output sites
  identify the state, one high per round. A single generated high
  can control future rounds.
- [Signed lookups](LOOKUP.md) feed a generated Octave bit to a finite
  series of tables. Each stationary first report selects the sign of
  the next count. The final station is at site zero.
- [The variable-date alarm](WATCH.md) reports if any state after a
  unary command was high. A single fixed word stays absent forever
  if all of those states were low.

The repeated machine has only eight register states. The three-instruction
machine does not feed updated, unbounded counters into a fourth instruction.
Combining the strengths of the two results remains open.

## From a row to a register

Use the coordinate `j` at the start of a slot. At tick `r` relative
to that boundary, inspect the two cells starting at `j+r`. Until
arrival they give the effective pair of a fixed period-34 clock.
The first deviation has a known prefix which identifies a pulse.
The complete ordering of the pulses is the same at every slot.

| Register | Delay in ticks | Pulse phase | Guaranteed prefix |
| --- | --- | --- | --- |
| 0 | 0 | 4 | 38 bits |
| 1 | 26 | 30 | 49 bits |
| 2 | 34 | 4 | 38 bits |
| 3 | 60 | 30 | 49 bits |
| 4 | 68 | 4 | 38 bits |
| 5 | 94 | 30 | 49 bits |
| 6 | 102 | 4 | 38 bits |
| 7 | 128 | 30 | 49 bits |

Each command traverses four sections of 1,194 cells. Every case
reaches the next boundary after 3,552 ticks at site `j−1224`.
The same western commands accept all eight input states. At a given
boundary, the time and site of every later command are determined
by the number of slots alone.

The [generator](octave.py) constructs a section by changing up to
thirteen eastern cells in a late layer of an idle clock, then
rewinding the entire 1,194-cell width under specified clock pairs.
The late change is a design method for preparing the initial row.
Rule 30 then runs normally. Nineteen sections, including the final
probe, have eight [kernel-checked cases](../../../Rule30/LampStopOctaveCheck.lean)
each. The [section proof](../../../Rule30/LampStopOctaveRoute.lean)
allows an arbitrary extension beyond the incoming pulse prefix.
It restores the intended western continuation at the common handoff.

## Command alphabet

The output string in the last column is indexed by the incoming state
0 through 7. For instance, `merge` changes 4 to 3 and fixes every
other value.

| Command | Meaning | Output string |
| --- | --- | --- |
| idle | Hold | 01234567 |
| s01 | Swap 0 and 1 | 10234567 |
| s12 | Swap 1 and 2 | 02134567 |
| s23 | Swap 2 and 3 | 01324567 |
| s34 | Swap 3 and 4 | 01243567 |
| r345 | Cycle 3 to 5 to 4 to 3 | 01253467 |
| s56 | Swap 5 and 6 | 01234657 |
| s67 | Swap 6 and 7 | 01234576 |
| merge | Send 4 to 3 | 01233567 |

The missing adjacent swap of 4 and 5 is `s34` followed by `r345`.
The [table generator](octave_compiler.py) traverses all 40,320
permutations and conjugates the single merge to obtain all directed
merges. The [local check](../../../Rule30/LampStopOctaveLocal.lean)
verifies every transposition and directed merge, each in 15 slots
including padding. The [compiler proof](../../../Rule30/LampStopOctaveCompiler.lean)
normalizes one target at a time. An image that occurs again is
redirected to its earlier representative. A fresh image is swapped
with the current label and that swap is undone after the recursive
call. This covers all 16,777,216 maps in 120 slots each.

## Three source instructions

Call the first selected counter X and the other one Y. Supply both
words in binary, most significant bit first, with optional leading
zeros. The first scan holds the lesser of 3 and the value seen so
far. Larger values cannot reach zero before the third test.

The next scan holds the first branch and a two-bit register for
instructions two and three. If instruction two reads X, the two
bits record the second test and the provisional third test. If it
reads Y, the first bit says whether the current Y prefix is zero.
The other bit preserves the test of the updated X until the
nonzero Y branch is settled. A later binary digit can turn zero
into a positive number, while a positive prefix stays positive.
This lets the same eight states handle all possible axis choices.

[Three.output_ok](../../../Rule30/LampStopOctaveThree.lean) relates the
final register to the actual program label. The installer uses a
fixed lookup for each bit of each word, a transfer table, a terminal
table and a pair of cancelling s34 commands. It does not evaluate
an input-dependent branch. For input lengths m and n the script has
`120(m+n+2)+2` command slots. The halt test includes every earlier
absorbing stop. Its 193-cell detector at −194 through −2 fires only
on the layout's scheduled date and only on the stopped branch.

[Three.raw](../../../Rule30/LampStopOctaveBinaryTap.lean) identifies
a single generated cell at the boundary between the words which
is high exactly when X is zero. For X equal to 0 or 1, changing
this one site on a diagnostic copy makes the entire later detection
history agree with the other value, leaving Y and all commands fixed.
The two outcomes can coincide when the program ignores the first test.

## Repeated one-hot outputs

A block of eight commands reads state zero and subtracts one modulo
eight. Eight such blocks emit the whole register as a one-hot word
and restore it. A 120-slot transition follows. This sequence repeats
on [periodic stock](../../../Rule30/LampStopOctavePeriod.lean).
Given round n and position k from 0 to 7, put `s = 184n+8k`.
The output at tick `3552s+63`, site `−1224s−4`, is high exactly
when the current register equals k.

On a separate copy, clear this generated high once. Every future
one-hot word then agrees with the path obtained by applying the
transition to k+1 modulo eight. Which later outputs differ depends
on the table. This [causal proof](../../../Rule30/LampStopOctaveFeedback.lean)
holds at every round and for an arbitrarily long future. The moving
sample schedule is an external reader. There is no stationary
all-time alarm for the infinite version here.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.octave_replay 0 s01
python -m research.general.lamp_stop.octave_replay 7 s67 --short
python -m research.general.lamp_stop.octave_feedback 7 12345670
python -m unittest discover -s tests/python/general -p test_lamp_stop_octave.py
```

The first AVX-512 run sends 0 to 1, sees a low detector input and
finds the stationary signal at tick 811,549. The short second run
sends 7 to 6 and sees a high detector input. The all-time claims
come from [Lean](../../../Rule30/LampStopOctaveAlarm.lean), while
the first replay checks the predicted tick and its two neighbors.

The feedback replay uses 1,184,448 western cells of the infinite
stock and the 305-cell launch at state 7. The ordinary first
word is `00000001`. The next word is `10000000`, since the
transition adds one modulo eight. Clearing the high at tick 198,975,
site −68,548, produces `01000000` as the next word instead. Both
runs sample Rule 30 directly. The replay truncates the stock outside
the requested light cones.
