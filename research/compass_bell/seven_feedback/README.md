# A generated equality bit controls a later alarm

Two inputs a and b are placed at sites 1037+15n and 1052+15n for any
n ≥ 0. True means replacing a one by a zero. Every other initial
cell stays fixed for a given distance and output mode.

At tick **5901+70n**, site **17** holds the equality of the original
bits. Both input positions recede with n, but the read position stays
fixed. The equality bit appears on the ordinary periodic background
as well as on both installations below.

A prepared control then uses the computed cell. Its 53 pulses can
select either XOR or XNOR, with the same detector watching 01 at
sites 0 and 1 on every tick.

| a | b | Computed site 17 | XOR first report | XNOR first report |
|---|---|---|---|---|
| 0 | 0 | 1 | Never | 5954+70n |
| 0 | 1 | 0 | 5954+70n | Never |
| 1 | 0 | 0 | 5954+70n | Never |
| 1 | 1 | 1 | Never | 5954+70n |

The single-cell diagnostic is especially useful here. In a separate
copy, toggle just site 17 at the read tick. In **every row of the
table and both modes**, a first report changes to permanent silence
or permanent silence changes to a report at that same tick 5954+70n.
The ordinary runs receive no edits.

## Arrival and selection

Start on the [period-15 background](../seven_edge/README.md).
The two sites are now 15 cells apart. On a single-defect run, the
[19-prefix family](../seven_dot/README.md) reaches a known location
at the read tick. With both defects the interference delays the
disturbance. The proof checks its first 840 seven-tick rounds from
sites 332 and 347, followed by arbitrary additional crossings. At
the read tick the first 64 positive sites are still undisturbed.

The low-bit-first positive words at the read tick obey these bounds.

| Case | Known prefix |
|---|---|
| a only | 32 bits equal to 0x77c657c1 |
| b only | 15 bits equal to 0x35de, then the same 32 bits |
| Neither or both | 64 bits of unchanged background |

Thus positive bit index 16, at physical site 17, holds XNOR. At the
read tick the prepared left control switches from the seven-tick
clock to one of two 53-pulse lists. Their low-bit-first integer codes
are `0x0fbfbffe177d45` and `0x1fbfbffe177d45`. Only their final
pulses differ. The initial left patches encoding these controls can
differ at many cells. The mode is chosen during installation.

A finite prefix certificate checks all combinations of input,
mode and diagnostic, with all cells above each known prefix free.
A last zero tests the output. The alternating tail then protects
every silent outcome forever, by the [closure construction](../seven_socket/README.md).

The time of selection is fixed from n, independently of a and b.
The left control is finite but grows with n. This construction
demonstrates a causal read after an unbounded transmission interval.
Qualification at an unknown time remains a separate problem.

## Replay and Lean

```sh
python3 -m research compass_bell_aperture_seven_feedback 0
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_feedback.py'
```

The replay checks all 16 cases, including the detector on every
tick through 67 ticks after the potential report. The proof covers
all future ticks.

Import `Rule30.CompassBellApertureSevenMounted` in namespace
`Rule30.Watched.Control.Seven.Edge`. Theorems `panel`, `assembled`
and `generated` give the uncontrolled physical computation.
Theorem `written` supplies the same site and the diagnostic on the
full circuit. Theorems `unchanged`, `literalPorts` and `mounted`
prove the two literal inputs and fixed exteriors. Theorem `programmed`
gives the ordinary result for either encoded mode.

## Two generated operands

The same unprepared evolution computes a second bit. At the read tick,
site 2 holds the implication from a to b. A second family of controls
reads both cells over a common 55 ticks, using four-bit truth table
g with bit index u + 2v.

| a | b | u at site 2 | v at site 17 | Index |
|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 3 |
| 0 | 1 | 1 | 0 | 1 |
| 1 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 | 3 |

Whenever the indexed bit is one, the ordinary first alarm is
**5956+70n**. Otherwise the detector stays silent forever. The left
control uses at most 6 × (5901+70n+56) cells before the fixed alternating
tail. As before, a and b affect only the two literal input sites.

Every Boolean function of u and v has a control. Both equal-input rows
produce the same pair. Consequently the ordinary program family gives
eight distinct predicates of a and b. The fourth operand pair (0,1)
appears in the diagnostic. In any of the four contexts, set sites 2
and 17 independently to any x and y at the read tick, leaving every
other cell intact. The result is exactly the chosen table entry for
x and y, with the same timing and permanent silence guarantee. This
checks the role of the two computed cells in the decision.

```sh
python3 -m research compass_bell_aperture_seven_pair 0 --gate 6
python3 -m research compass_bell_aperture_seven_pair 0
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_pair.py'
```

The second command checks all 16 programs, four ordinary inputs and
four diagnostic assignments per input. Each unedited local replay is
compared against the trajectory from the installed initial row.

Import `Rule30.CompassBellApertureSevenPairCircuit` and open the nested
namespace `PairGate`. Theorems `computed` and `writes` give the input
values at the read tick. Theorems `verified` and `allMaps` certify the
16 programs and their truth tables. Theorems `wired`, `fixedElsewhere`,
`inputsAt` and `final` give the finite installation, literal ports and
ordinary decision. Theorem `arbitrary` covers the diagnostic.
