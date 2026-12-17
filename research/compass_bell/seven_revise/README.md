# One generated control changes the distant decision

For every N ≥ 14 the [two-input installation](../seven_duet/README.md)
contains a generated copy of **NOT b at tick 774, site 15N+2**.
This is the operand used by the [first moving XOR and simultaneous
refresh](../seven_loop/README.md) at relative tick 48.

Compare two runs from the same initial row. Leave the first alone.
At tick 774 in the second run, flip that one cell, then let Rule 30
continue unaided. At the common read tick 726+70N, the two outputs of
the modified run at sites 15 and 16 are now **11 in every context**.
The effect lasts across arbitrarily many complete transits.

For a programmed function p of the original inputs, the stationary
01 detector reports p(a,b) on the ordinary run and p(1,1) after the
edit. A positive result first appears at tick 775+70N on the original
clock. A negative result stays silent forever. In particular, selector
8 computes AND on the two original inputs and selector 7 computes NAND.
On 00, 01 and 10 the one-site edit requests a report with selector 8
and suppresses one with selector 7. On 11 both decisions are unchanged.

The edit is a diagnostic intervention in a separate run. The ordinary
installation receives no intervention. This establishes long-range
dependence of the fixed detector on a generated control even though
the edited trajectory need not follow the ordinary sequence of gates.

## A second test without a selector

The two bits being 11 has a physical explanation. With no selector
installed, the intervention makes the disturbance arrive later in
all four cases. At the common read, the first 30 positive sites are
still the undisturbed periodic background. The prepared left side
reaches the same two generated bits, then tests its selected function.

| a | b | Ordinary pair | First 01 | First 01 after the edit |
|---|---|---|---|---|
| 0 | 0 | 10 | 784+70N | 1106+70N |
| 0 | 1 | 00 | 763+70N | 1169+70N |
| 1 | 0 | 01 | 770+70N | 2009+70N |
| 1 | 1 | 11 | 882+70N | 2590+70N |

The proof carries a full initial cone through 774 ticks, flips the
control and advances three ticks to the next multiple of seven.
It verifies entry into the [19-prefix family](../seven_dot/README.md)
after another 77, 76, 206 or 379 seven-tick rounds in table order,
starting with N equal to 3, 2, 3 or 12 respectively. Translation by
one spatial period gives every larger distance. Two more undisturbed
periods suffice for the common selector test at N ≥ 14.

## Verification

Import `Rule30.CompassBellApertureSevenReviseControl`. In
`Rule30.Watched.Control.Seven.Edge.Duet.Revise`, the theorem
`edited` gives the unprepared first report, `position` gives the
30-bit prefix, `both` gives the two final bits on the prepared row
and `lasting` gives the programmable decision. Time in `edited` and
the final part of `lasting` is measured from the edited snapshot,
so add 774 for the initial clock.

```sh
python3 -m research compass_bell_aperture_seven_revise 14
python3 -m research compass_bell_aperture_seven_revise 14 --gate 7
python3 -m research compass_bell_aperture_seven_revise 20 --gate 8
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_revise.py'
```

Replay uses the orbit runner's single-cell flip and records the
stationary detector every tick through the displayed last tick.
Permanent silence follows from the Lean proof.
