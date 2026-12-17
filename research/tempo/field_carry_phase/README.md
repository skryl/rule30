# An editable phase on a generated tag command

An eight-phase cyclic tag program writes a string of variable-length
blocks. On the second pass a generated one writes one or two copies
of the same eight-bit word, depending on its phase. A generated probe
at the end either marks or leads into an unbounded live computation.
For this language the marked-run question is exactly odd parity.

The construction uses [Carry](../field_carry/README.md). It reads every
occupied generated command from completion of the input pass through
the probe. A single change to the phase reading changes the real
Queue wait at **every subsequent test** and reverses the eventual
stationary oscillator result. The number of these tests is arbitrary
and finite.

## Source

Write `H = 10000000`, `S = 00010000`. The appendants in order are
`HH`, `00000000`, `1000`, `S`, `H`, then three empty words. The
marked command is phase 7 on a one. Start at phase zero, substitute
`01000000` for each zero and `00100000` for each one in the input,
then append `00011000`. The first pass emits one block per input
bit followed by `SH`.

An eight-zero block preserves phase. A four-bit block starting
with one swaps phases 0 and 4. Phase 0 emits two H blocks and
phase 4 emits one. The one inside S therefore arrives at phase
3 or 7. On phase 3, S keeps reproducing and the number of H blocks
doubles on every subsequent pass. Theorems `written`, `prefixPath`,
`grows`, `marked` and `firstMark` prove these statements directly
from the cyclic tag transition. For any fixed n, inputs consisting
of 2k+1 ones followed by 2(n−k) zeros have distinct first marked
command dates 32n+23−8k for k from zero through n.

## Physical tests

For m data bits install floor(m/128) copies of gate 12 with operand
zero, then gate 6 (XOR) for each bit, then gate 8 (AND) with operand
one. The leading copies give the first pass enough simulated time.
The literal tape parser takes position 2 from each data block.
The number of cards is N = floor(m/128)+m+1. The patch has
151+15637N sites. There are no input-dependent selectors or
command dates supplied to the installer. The first selector is zero.

At card index i put j = 159+15637N−1181i. The first real Queue
launch is at 1668i+1100. The recorded selector a determines a wait
of one tick if high and three ticks if low. At the second launch
take seven sites starting at j−1100, indexed 0 through 6. Write
their values as z. The fixed local reading is

```
b = z[4] OR NOT z[3]
q = (NOT z[0] AND NOT z[3]) OR z[1]
a = z[6] XOR b
phase = 4a + 3q
head = b
```

Here q denotes the terminal probe. The high endpoint z[6] is
decisive in all six cases. Toggling it on that date changes the
phase by four, preserves the head and command class, and reverses
the register actually emitted. Every remaining data card and the
probe use the other selector and hence the other Queue wait.
Interventions on the two raw Queue taps are separate experiments.
On any positive input either individual raw change anywhere prevents
the stationary report forever. A double raw change at a data card
restores the report.

At site 2 the period-11 word `01111011111` repeats forever on a
miss. On a hit the first disagreement with eleven ticks earlier
is a missing high at 314+30580N. The ordinary spatial detector
`0011` at −2 through 1 first fires the next tick. The clock is
checked continuously across the changes above.

## Scope and replay

The generated phase, the moving head readings, Queue waits and
stationary clock are physical. The Queue jobs are the two-symbol
jobs from Carry. They do not each parse the whole eight-phase tape.
The global source-step simulation is single-valued. It uses the
whole row to identify the source history, including intermediate
zeros and the growing branch after the final local probe. There is
no claim of continuing local head readings on that infinite suffix.
The input determines all future block heads independently of the
generated phase. This restricted language supplies a linear bound
on any first source mark. The stationary deadline depends only on
input length, including across the different positive source dates
in the family above.

The Lean modules start with
`Rule30/CompassBellCrestTempoFieldCarryPhase.lean` and end with
`Rule30/CompassBellCrestTempoFieldCarryPhaseFamily.lean`.
The main statements are `every`, `downstream`, `probeBreaks`,
`dataRawBreaks`, `probeRawBreaks`, `functional`, `oscillator`,
`repeater` and `family` in `Queue.Flare.Carry.Phase`.

```sh
python3 -m research compass_bell_crest_tempo_field_carry_phase 10
python3 -m research compass_bell_crest_tempo_field_carry_phase 10 --edit 0
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_phase.py
```

The replay samples both candidate dates and selects the one
indicated by the observed first tap. It compares the observed
seven-cell readings to an independently stepped tag table.
For `10` the launches are 1103, 2769, 4437. The first missing
high is at 92054 and the first spatial alarm at 92055. Changing
site 45976 at tick 1103 moves the following launches to 2771
and 4439. The reporter stays silent. The numerical replay goes
through 22 ticks past the deadline. The infinite statements are
Lean theorems.
