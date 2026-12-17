# A generated singleton and the site-2 clock

The cyclic tag system has appendants `(0, 1, 001, ε)`. It starts at phase
zero. Each step removes the head bit, appends the current rule on a one,
and advances the phase. Empty tapes stay empty. The initial domain here
is all four two-bit words.

| Input | Step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|---|
| 00 | 0 | ε | ε | ε |
| 01 | 1 | 1 | 001 | 01 |
| 10 | 00 | 0 | ε | ε |
| 11 | 10 | 01 | 1 | ε |

Step 2 on the live branch consumes the last original bit and writes a
new singleton 1. Step 3 consumes that singleton and writes 001. The
last two symbols survive until the next round. This cycle is exact
for every round. At step 2, the generated words across the four inputs
have lengths zero, one and two.

## Fixed physical schedule

A Pent transfer takes 6566 Rule 30 ticks. Four fixed maps repeat once
per round. The words follow from a label and the phase of the command.

| Phase | Label 0 | Label 1 | Label 2 | Label 3 | Label 4 | Destinations in label order |
|---|---|---|---|---|---|---|
| 0 | 01 | 00 | 10 | ε | 11 | 0 1 2 3 4 |
| 1 | 1 | 0 | 00 | ε | 10 | 4 3 0 3 2 |
| 2 | 0 | 0 | 01 | ε | 1 | 3 3 0 3 4 |
| 3 | 1 | 1 | 1 | ε | 001 | 3 3 3 3 0 |

The checked relation
`Tag.pop` is the ordinary cyclic tag update for every entry, including
the duplicate encodings of 0 and 1. `Tag.faithful` and `Tag.readback`
identify the full residual at every physical return. The command tape
is synthesized from the maps and the number of rounds alone.

For R ≥ 1 rounds let T = 26264 R and
K = 10 + 8 T − 11 ⌊(2 T + 2)/3⌋. The read pin P = 29 + 13 K is the
same site on every return. The finite patch occupies [9, P+46) with
the standard 143-bit Flare period to the west and zeros to the east.
The inputs 01 and 11 differ only at P. On every input the terminal
Flare key is identical. At tick T the packet's low bit at P is one
exactly when the residual is empty.

The observer watches site 2 at **every tick starting at zero**.
Its pattern begins `01111011111`. For input 01 this repeats forever,
including after the four commands per round have run out. For every
other two-bit input the first missing high is at D+1, where
D = T + 53 + 26 K. Equivalently the first consecutive zero pair
starts at D and the spatial word 000 occupies sites 1 through 3 then.
The detector needs neither the start phase nor the report date.

## Physical intervention

During any zero-based round k < R on 01, the pin reads zero at
6566 (4k+1) and one at 6566 (4k+2). Toggle just P immediately after
that second sample. It replaces the generated singleton 1 by 0.
The same third command now empties the tape at 6566 (4k+3) and every
remaining command preserves the empty state. All earlier site-2 bits
agree with the unedited orbit through D inclusive. At D+1 the edited
orbit loses its high. The intervention is a separate diagnostic
experiment. Ordinary detection uses an unmodified Rule 30 orbit.

For R = 1, P = 227685. The edit at tick 13132 gives an empty label
at 19698. The terminal transfer ends at 26264. The first zero pair
begins at 481629 and the clock breaks at 481630. The same schedule
also gives a positive example without intervention from 11 and a
perpetually quiet example from 01.

## Reproduction

```sh
lake build Rule30.DoubleTapePentTagEdit
make orbit_fast preload_fast
python -m research double_tape_pent_tag 01 --full
python -m research double_tape_pent_tag 01 --full --edit 0
python -m research double_tape_pent_tag 11 --full
python -m unittest discover -s tests -p test_double_tape_pent_tag.py
```

Python checks finite light cones. The Lean theorems have no observation
cutoff. In `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag` the
main results are `correct`, `only`, `quiet`, `emitted`, `emptyAfter`,
`history`, `intervention` and `delayed`. Lean's parameter r counts extra
rounds, so R = r+1.

## Scope

The same command schedule separates genuine exhaustion from ordinary
completion of the schedule. It reports at a common terminal window.
It does not signal at the respective source steps 2, 3 and 4. The
intervention can be arbitrarily late across a family of installations.
Each installation still has a fixed number of commands and one final
opening. The packet represents a finite set of residual words of
length at most three. Unbounded generated storage and indefinite
rearming for an unknown exhaustion time remain open.
