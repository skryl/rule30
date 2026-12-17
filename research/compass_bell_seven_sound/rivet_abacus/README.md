# A fixed local alarm after unboundedly many cyclic tag writes

For every positive multiple of seven `m`, choose two bits `a,b`
and any word `u` of length `m`. There is one ordinary Rule 30
trajectory with all of the following properties.

* Each source state has an exact tape display, through first
  emptiness or forever. Each tape uses cells from one row.
* Each of the `m` independent input choices determines which of
  two commands appends a zero. Both occupancy cells for that
  write are low one tick before the display, then exactly one is high.
* When `a ≠ b`, the first empty tape has index **8m+7**. At that
  same tick the four fixed sites **−3 through 0** first read **0010**.
  The site at 0 misses its expected high. The first vertical
  **00100** at −11 ends 19 ticks later.
* When `a = b`, all seven commands of a continuing cycle repeat
  every 13 ticks. The clock keeps all of its highs. Neither alarm
  occurs, at any time.

The observer watches every tick with no input or timing parameters.
The separate tape display uses the command index and the block
count. The installation has a fixed program and unbounded input
length. It precomputes neither a tape trace nor an alarm trace.

**Scope.** The block choices affect the queue but conserve the
number of zeros. The ordinary outcome depends only on the two
leading inputs. [Tally](../rivet_tally/README.md)
computes their parity early. The distance sets the remaining flight
time. In particular the long tape is not making a new late halting
decision. The independent block data move east and are kept outside
the alarm's dependence cone through the first possible break.
This gives no reduction from arbitrary cyclic tag halting. The
comparisons below allow repeated edits as experiments on other
histories. No edits occur in the ordinary run.

## Source and installation

The cyclic appendants are **(0, 0, 1, 001, 00, 1, 001)**. Start
at phase zero, with tape `ab1` followed by one seven-letter block
`0000uᵢ(1−uᵢ)0` for each choice. Command zero denotes the initial
state. The first two letters append an optional zero apiece. The
third writes one. Each block starts at phase three. At phase zero
or one it appends its own zero, depending on its bit.

At command `3+7m` the tape is `0^(a+b) 1 0^m`. The generated one
now enters phase 3, 4 or 5.

| a+b | Written by that one | Tape at command 6+7m |
| --- | --- | --- |
| 0 | 001 | m zeros then 1 |
| 1 | 00 | m zeros then 0 |
| 2 | 1 | m zeros then 1 |

The remaining `m` zeros disappear one by one. Since `7` divides
`m`, the last singleton reaches phase 6. On a zero it empties.
On a one it writes 001, starting the repeating list of tapes
`001, 01, 1, 1, 001, 01, 1`.

Put `N = 8 floor((m+2)/4) + 4`, `s = 533N`, `F = 1677N + 30` and
`W = 1024 + 2F`. Use the ordinary Canal field through s at phase 8.
Put these W-bit segments in increasing site order, low bit first,
starting at s+1.

1. `0x10be7af8 + 1024a + 65536b`.
2. One `2 + 16uᵢ` per block in the order of the input.

All unused bits in the segments are zero. Higher sites are free.
Changing any one independent input changes just one physical cell.
The width of this simple buffered implementation grows quadratically
in m.

## What the cells do

The right-moving frames read positions relative to s+t and to the
start of each data segment shifted by t. The frame beginning
at pin +11 returns after 512 ticks. Five sites farther west it
returns after 1024. The first part of the display selects seven
residues of the shorter return, followed by two readings of the
longer one. For the latter readings +9 is high on 00 and +10 is high
on 11. The smaller data segments each return after eight ticks.
Relative positions 2 and 0 hold the two write indicators. The
clock uses residue 3 mod 8 for these reads. Both sites are blank
at residue 2. Positions 5 and 6 supply the zero payloads.

Write `j = 0,…,m`. At command `7m+6+j` the tape consists of
`m−j` occupied zero slots followed by the complement of a single
physical cell. Its position and time are

```
site = 50 + 656(m−j)
tick = F − 159 − 2064(m−j)
```

These successive cells are sixteen Canal stations apart. On an
active branch the 72-bit [Ballot Train](../../canal/ballot_train/README.md)
is regenerated at each visit. Both initial unequal inputs reach
that same window four stations from the sender. The quiet branch
retains undisturbed clock medium before the receiver.

### A causal test on every remaining command

Independently at each of the m+1 readings, allow one diagnostic
flip of that very cell. All other cells and transitions follow
ordinary Rule 30. A flip deletes a live packet or starts a new
one from the undisturbed medium. In either case the **next** visit
again supports both choices. The key invariant distinguishes a
regenerated train from a quiet stretch of 656 sites with permanent
silence farther west if there are no more edits.

After each chosen action, the entire tape shows the new last
symbol and the surviving zeros. Each subsequent command follows
that substituted tape until another edit. The controls can be
arbitrarily long and adjacent. The four-site alarm occurs exactly
when the parity of a, b and all the edits is odd, with the same
first date F. The comparison exercises repeated causal access
to one generated symbol. Producing those choices autonomously from
new data would require another construction.

For example, `a,b = 0,1` and `u = 1010010` give `m = 7`.
The eight taps start at site 4642 at tick 18963 and end at site
50 at tick 33411. Command 63 first empties at tick 33570.
Intervening at indices 0, 1 and 7 gives permanent silence.

## Reproduction

```sh
python3 -m research compass_bell_aperture_seven_sound_rivet_abacus 01 1010010
python3 -m research compass_bell_aperture_seven_sound_rivet_abacus 01 1010010 --flip 0 1 7
python3 -m unittest discover -s tests -p '*rivet_abacus.py' -v
```

The Python replay evolves the exact input cones, then compares
the tape sequence with a separate source evaluator. Its clock checks
a finite interval. Lean proves the unbounded results. Import
`Rule30.CompassBellApertureSevenSoundPortRivetAbacusSignal` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Abacus`.

* `solve`, `Install.first` and `unbounded` cover the ordinary run.
* `Install.write` and `Install.diagnostic` locate the writes and edits.
* `Armed.next` and `Armed.signal` give the local control invariant.
* `Install.controls`, `Install.verdict` and `natural` give the comparison
  displays, first dates, and the identity of the unedited trajectory.
