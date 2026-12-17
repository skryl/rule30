# A single generated appendant controls the report

The [one-cell intervention](../seven_revise/README.md) has an
exact counterpart in the [fixed cyclic tag program](../seven_anchor/README.md).
Use the [ordered list of active instructions](../seven_order/README.md).
In the first transit, the sixth instruction on that list handles
the generated control NOT b at tick 774 and site 15N+2. Its head
bit is one. The program has already consumed the entire original
tape and has yet to execute a marked instruction.

| b | Ordinary phase | Ordinary appendant length | Substitute phase | Substitute length |
|---|---|---|---|---|
| 0 | 274 | 4230 bits | 259 | 3384 bits |
| 1 | 259 | 3384 bits | 274 | 4230 bits |

In one diagnostic run, consume that head and advance the phase as
usual. Append the word from the other phase **once**. Resume the
same cyclic tag program immediately. The remaining tape before the
append is unchanged. No other instruction is redirected.

For every N ≥ 14 and every programmed function p, the ordinary source
reaches its mark exactly when p(a,b) is one. The diagnostic source
reaches it exactly when p(1,1) is one. In either run a negative
answer means the source stays nonempty and unmarked forever.

The two answers coincide respectively with the ordinary physical
run and the physical run after flipping a single generated cell.
Both physical runs test the same stationary 01 detector on every
tick. When positive, either first report occurs at 775+70N. These
are two separate diagnostics for causal dependence. Ordinary runs
have no outside intervention.

## Why this works

A data token stores one active bit at the address for its value.
Its total input width is fixed. Substituting the other appendant
preserves the rest of the current token. The remaining zeroes are
consumed without marking. At the token boundary the source reaches
exactly the same configuration as a scan of a frame whose one
physical data digit had been changed before the scan. This includes
the same phase, the same remaining data and the same appended words.
The changed appendant itself has a different length. The rest of
the computation follows the usual fixed table.

The proof counts the entire preceding clock, separator, data tokens
and leading zeroes to identify the exact binary step. A general
version applies at every unmarked frame of a supported row. For
tick d ≥ 16 and any site 1 < i ≤ 15R+d, flipping the physical cell
at that tick and substituting the corresponding appendant have
the same eventual detection result. For this version the orbit must
have been quiet before d. The site restriction keeps the tagged
detector and the periodic exterior intact.

## Verification

Import `Rule30.CompassBellApertureSevenMirrorControl`. In
`Rule30.Watched.Control.Seven.Edge.Anchor`, `causal` is the joint
programmed result. `Changed` marks the precise instruction within
one strictly ordered list. `optionPhase`, `optionWidth` and
`alternative` prove the phase, length and distinction of the
appendants. `replace` and `atFrame` give the general correspondence.
`oneDigit` and `substitute` prove the exact rejoining point.

```sh
python3 -m research compass_bell_aperture_seven_mirror 0000 --ticks 2
python3 -m research compass_bell_aperture_seven_mirror 0001 --ticks 2
python3 -m research compass_bell_aperture_seven_mirror 1101 --cut 1
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_mirror.py'
```

The examples execute a literal binary tape on short patches starting
at site −1. They skip runs of zeroes, change one appendant and check
the entire output tape of that scan against the one-digit edit.
In the third example a generated head one at step 220850092
selects phase 100. Substituting phase 85 removes the tick-2 alarm.
This finite test observes three physical ticks. The Lean theorem
covers every later tick in the programmed family.
