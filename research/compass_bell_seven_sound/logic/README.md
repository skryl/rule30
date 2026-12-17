# A literal program bit and two data bits on one oscillator

Change **one** initial cell to switch the cyclic tag program. Two
other cells hold the tape. For all eight settings, **0010 at fixed
sites −3 through 0** appears on the Rule 30 orbit exactly when the
tape eventually empties. The first report is the first phase error
of site 0 against thirteen ticks earlier.

On **every noninitial command boundary of every halting run**,
flipping the actual moving tap in a separate diagnostic copy erases
every simultaneous tape parse and keeps the oscillator in phase
forever. This includes two consecutive generated heads and the empty
endpoint in the longest computation.

## All settings

Write the input as pab. The program has five cyclic appendants
**p, 1, 01, ε, 01** and starts at phase zero on tape **ab**.
An initial bit of 0 in the first appendant means the one-letter
word 0. The fourth appendant is empty.

| pab | Commands before empty | Empty tick | Returning trials | Trigger tick | First 0010 |
|---|---:|---:|---:|---:|---:|
| 000 | 2 | 18 | 20 | 277 | 285 |
| 001 | never | — | ∞ | — | never |
| 010 | 3 | 54 | 52 | 693 | 701 |
| 011 | 4 | 126 | 62 | 823 | 831 |
| 100 | 2 | 18 | 16 | 225 | 233 |
| 101 | never | — | ∞ | — | never |
| 110 | never | — | ∞ | — | never |
| 111 | never | — | ∞ | — | never |

When p is zero the answer is the implication b → a. When p is
one only tape 00 empties. Each negative reaches tape 1 at phase
two after seven commands. Five more commands return to that state,
with a fresh 01 written in every such cycle. Their oscillators
enter a closed quiet set by tick 559.

## One 48-bit preparation

Use the [Canal](../../watch_head_canal/overview/README.md) medium through site zero.
Put the following integer at sites 1 through 48, low bit first,
and zeros beyond.

```python
0xa81d3c8f269c ^ (p << 42) ^ (a << 39) ^ (b << 37)
```

The switches are literal. Site 43 holds p, site 40 holds a and site
38 holds b. The formula contains neither a stopping time nor a
computed verdict. There are no changes to the ordinary run after
time zero.

An independent [binary Queue](../../quick_stop/binary/README.md) reader uses
strobe period 2 and right boundary 43. At every strobe the raw
appendants p10101 are still present in moving coordinates 43 through
48. The reader uses lengths 1, 1, 2, 0, 2. It derives its starting
age from sites 40 and 38. The Lean relation `Reached` follows only
actual raw-table moves and `Ended` tests for an empty parse there.

The stationary detector needs no address, moving tape reader,
program, strobe or candidate date. The [Port](../port/README.md)
trial at sites 4 through 8 reappears every thirteen ticks until a
trigger. On the first three positive inputs above, the trigger
operand is 8. On 100 it is 17, with site 4 still high. Both give the
first four-site alarm eight ticks later.

## Eleven tests at actual contacts

At command count i the tap has rank i + 1. Time difference between
two launch ages equals twice their difference in strobes. Changing
a head bit with the same remaining tape shifts the age by exactly
2^(i + 1), as does replacing empty by the singleton zero. The tap
is the rightmost discrepancy under that change in the moving band.
On all four halting runs it reads the literal head while occupied
and **p when empty**. This polarity statement is restricted to the
halting runs. For example, on 111 the second logical head is high
while its physical tap is low.

| pab | Command count | Tape | Tick | Site | Tap |
|---|---:|---|---:|---:|---:|
| 000 | 1 | 0 | 6 | 44 | 0 |
| 000 | 2 | ε | 18 | 55 | 0 |
| 010 | 1 | 00 | 18 | 56 | 0 |
| 010 | 2 | 0 | 30 | 67 | 0 |
| 010 | 3 | ε | 54 | 89 | 0 |
| 011 | 1 | 10 | 18 | 56 | 1 |
| 011 | 2 | 01 | 86 | 123 | 0 |
| 011 | 3 | 1 | 110 | 145 | 1 |
| 011 | 4 | ε | 126 | 158 | 0 |
| 100 | 1 | 0 | 6 | 45 | 0 |
| 100 | 2 | ε | 18 | 56 | 1 |

For each line, complement just the indicated cell on a separate copy.
The original program calibration then rejects every tape at every
address in that row. A finite certificate locates the rightmost
discrepancy with a comparison age strictly between two successive
taps. A genuine change of age cannot produce this. Independently,
Rule 30 carries the copy into an invariant quiet set, so the face
keeps repeating in its original phase forever. Restoring the
original value gives the ordinary alarm.

On 011 changing the second input at tick 18 also changes the first
generated tap at tick 86. Changing the second generated tap at tick
110 changes the empty tap at tick 126. The edit at tick 86 preserves
the values at both later tap sites and still suppresses the break.
Hence the detector cannot be explained by reading the last tap
value alone.

The opposite direction occurs on 111. Complement the second tap at
tick 34, site 73. This destroys every simultaneous parse and causes
the first oscillator failure at tick 623. The untouched orbit runs
and stays in phase forever.

These controls demonstrate causal sensitivity to individual
contacts. They do not establish that the fixed station implements
the moving parser. The domain is finite. Every positive empties
within four commands, and the negative station can lock long
before late productive commands. Uniform detection of arbitrarily
late source exhaustion remains open.

## Reproduction

```sh
python -m research compass_bell_aperture_seven_sound_logic 011
python -m research compass_bell_aperture_seven_sound_logic 011 --edit 86 123
python -m research compass_bell_aperture_seven_sound_logic 111 --edit 34 73
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_logic.py'
lake build Rule30.CompassBellApertureSevenSoundPortLogic
```

Python checks every tick through the chosen horizon or first
departure. The infinite statements are proved in Lean. Open
`Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic` and see
`pins`, `rowRead`, `readout`, `command`, `follows`, `terminal`,
`allContacts`, `generated`, `active`, `chain` and `reverse`.
