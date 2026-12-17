# Two adjacent generated cells retain both inputs

On the [period-15 background](../seven_edge/README.md), place a
22-cell patch starting at site **106+15n**. Its bits, in increasing
site order, are the low 22 bits of `0x1fb80d` starting at the least
significant bit. Write the literal bits a and b at sites **107+15n**
and **120+15n**. No other initial cell depends on either input.

At **726+70n** ticks the two adjacent cells at sites **15 and 16** hold
the equality bit and a copy of a. Call these u and v. All four pairs
occur without intervention. Recover a as v and b as the equality of
u and v. The same patch gives four distinct first alarm times with
the usual 01 detector at sites 0 and 1.

| a | b | u | v | First alarm without a selector |
|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 784+70n |
| 0 | 1 | 0 | 0 | 763+70n |
| 1 | 0 | 0 | 1 | 770+70n |
| 1 | 1 | 1 | 1 | 882+70n |

## Reading the pair

A programmable installation preserves both generated bits. One of
16 fixed control words chooses a Boolean map g on the pair. Index
the truth table by u + 2v, with the lowest bit at index zero.
If the indexed bit is one, the stationary detector first fires
**49 ticks after the read**, at **775+70n**. If it is zero the
detector stays silent forever. It is checked on every tick from
startup. Because the pair is invertible, all 16 Boolean functions
of the original inputs are available too.

In a separate diagnostic, replace just sites 15 and 16 by arbitrary
x and y at the read tick. The subsequent decision is exactly g(x,y)
in **all four input contexts**, including single-site flips. For
example, program 6 gives the XOR of the two computed bits. On the
ordinary orbit this equals the complement of b. Toggling just one
computed cell reverses that outcome. Toggling both restores it.

The selector uses a left patch of length 6 × (776+70n) followed by
an alternating exterior. Its timing is fixed from n before launch.
The 22-cell patch alone computes the pair on the periodic background.
The selectable Boolean decision needs the prepared left side.

## How the four signals propagate

After padding the patch by three periods for a=0 or four for a=1,
the four trajectories enter the [same certified family](../seven_dot/README.md)
after 72, 69, 80 and 96 seven-tick rounds in table order. Each
additional period extends the transit by exactly 70 ticks. A final
partial transit retains the following positive prefixes at the common
read tick. The selector certificates allow arbitrary higher bits.

| a | b | Remaining periods at the last crossing | Ticks from that crossing | Prefix width | Low bits |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 12 | 42 | 0x172f6b04161 |
| 0 | 1 | 1 | 33 | 30 | 0x44f0961 |
| 1 | 0 | 1 | 26 | 34 | 0x656c8161 |
| 1 | 1 | 3 | 54 | 49 | 0xebd660b0c161 |

The earlier [implication and equality pair](../seven_feedback/README.md)
merged the equal-input cases. The short patch here separates those cases
before the read.

## Replay and formal statements

```sh
python3 -m research compass_bell_aperture_seven_duet 0 --gate 6
python3 -m research compass_bell_aperture_seven_duet 0
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_duet.py'
```

The script checks 16 programs, four literal assignments and all four
diagnostic pairs per assignment. Function `natural` independently
replays the unprepared run. Function `compile_table` converts a
literal-input table indexed by a + 2b to one on the generated pair.

Import `Rule30.CompassBellApertureSevenDuetCircuit` and open
`Rule30.Watched.Control.Seven.Edge.Duet`. Theorems `natural`,
`information`, `generated`, `inverse` and `full` specify the unprepared
flight. Theorems `verified`, `writes` and `arbitrary` certify the
selector with the independent diagnostics. Theorems `wired`,
`inputsAt`, `fixedElsewhere`, `final` and `every` give the finite
installation, literal input property and all 16 ordinary decisions.
