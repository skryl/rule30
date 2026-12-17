# Rule 30 generates and filters Track data at three fixed sites

Start the eight-phase [Track machine](../../../Rule30/DoubleRelayBobbinTrack.lean)
in its true half with a binary register `v` and literal program `111110000`.
The first substitution takes the odd-indexed bits of `v`. A low emits
`0` and a high emits the nine-bit program. Write `y` for the result.

For every input length, three fixed sites of one Rule 30 orbit give
the following streams. Indices start at zero.

| Site | Tick | Value for each `i < len(y)` |
|---|---|---|
| −17 | 148 + 11i | `y[i]` |
| −15 | 150 + 11i | `y[i]` on even indices, zero elsewhere |
| −13 | 152 + 11i | `y[i]` on indices 2 modulo 4, zero elsewhere |

If `len(v)` is 3 modulo 4, the first three Track phases are true,
false, true. The even slots at site −15 are exactly the second register.
Slots 2 modulo 4 at site −13 are exactly the control bits for the
following substitution. The proof of these phase changes is
[`programSteps`](../../../Rule30/MovingReelSieveTrack.lean).

For example, on input `0000010` the odd lane is `001`.

```text
−17    00111110000
−15    00101010000
−13    00100010000
         ^   ^   ^
         1   1   0
```

One high thus produces two selected highs. More generally,
[`growth`](../../../Rule30/MovingReelSieveGain.lean) proves that
`00000100` repeated `n` times followed by `0000010` gives `110`
repeated `n+1` times at the selected positions. This doubles the
number of highs for this unbounded family in one passage.

## Physical input and checks

The input contains one pulse per original bit, with the odd lane first
and the even lane archived after it. Each high takes 99 ticks and uses
one of [four pulse templates](../../../Rule30/MovingReelSieve.lean), determined
solely by its index modulo four within its lane. Each low takes eleven
ticks. Both output widths are 1 modulo 4, which keeps the filters
aligned independently of every preceding data value.

A [143-tick launch](../../../Rule30/MovingReelSieveStart.lean) creates the
marker. [Column reconstruction](../../../Rule30/MovingReelSieveColumn.lean)
supplies the western input. A nine-cell condition protects the marker
against the remaining eastern continuation and returns at every pulse
boundary. The [local checks](../../../Rule30/MovingReelSievePins.lean) and
[concatenation proof](../../../Rule30/MovingReelSieveRun.lean) cover arbitrarily
many input symbols. For a length-`n` register, all initial sites outside
`[−40−4576(n+1), −127]` agree with one fixed period-143 background.

The [single-cell tests](../../../Rule30/MovingReelSieveGain.lean) are separate
diagnostics. Flipping the first site at its sample time flips both
later samples of that slot. Flipping the second flips the third. These
follow from left permutivity. No edits occur in the construction itself.

Run the independent replay with

```sh
python3 -m research moving_reel_sieve 0000010 --full
python3 -m unittest discover -s tests -p test_moving_reel_sieve.py
lake build Rule30.MovingReelSieveGain
```

By default the replay builds enough of the input for its sampled
light cones. `--full` installs the complete finite support bound.

## What remains

The construction supplies the selected controls but still needs to
feed them back into a new physical substitution. It covers this one
literal program. The [quiet theorem](../../../Rule30/MovingReelSieveTrack.lean)
keeps the four-cell receiver at −2 through 1 free of `0011` forever,
including startup and after the archived lane. The alarm mechanism of
[Bloom](../bloom/README.md) is separate.
