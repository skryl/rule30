# A stationary NAND controls the returning pair

The NAND made by two independent cyclic tag data bits has a
physical effect on the next queue. Lowering that one output on
the terminating **10** input adds the generated **11** behind an
older zero. The zero is still the head. The pair then comes back
every eleven ticks forever. At a later copy of NAND, the opposite
edit on the live **11** input removes the returning pair. One
fixed eight-site alarm recognizes the first empty command in
both ordinary and edited runs, checking every tick from zero.

## Logic on unedited runs

Use the [PairTag NAND](../counter_race_pair_tag_nand/README.md)
installer and the ordinary cyclic program **(0, 11, ε)**. The
input is 26(n+1) copies of **001** followed by **xy**. The
western strip needs only n and x. A single eastern pin sets y.
Write T = 286(n+1)+9 for the first command that reads x.
The following are raw cellular automaton values for every n.

| Tick | Site 8 | Site 9 | Site 10 | Site 11 |
|---|---|---|---|---|
| T | x | 1 | 0 | y |
| T+1 | 0 | ¬x | ¬y | |
| T+2 | x | NAND | x | 1 |
| T+3 | | | AND | ¬x |
| T+5 | NAND | | | NAND |
| T+9 | NAND | | | |
| T+10, when x=1 | | AND | | |

Blanks impose no condition. Both gates take x and y as arguments.
Site 10 gives **¬y, x, AND** on three consecutive ticks. Site 11
gives **y, ¬x, NAND** at offsets 0, 3 and 5. The complemented
operands at T+1 also admit a direct substitution check. Overwrite
sites 9 and 10 with ¬a and ¬b on any of the four orbits. At T+2,
sites 8 and 9 are a and NAND(a,b), for all sixteen combinations.

## One change per trial

The unedited 10 input reads a one and writes a zero at T. It
reads the remaining original zero at T+1 and then the generated
zero at T+2. Its next command, at T+11, sees an empty tape. On
separate copies of this orbit, make **any one** of these changes.

| Replay pin | Time | Site | Change |
|---|---|---:|---|
| input | T+1 | 10 | 1 → 0 |
| nand | T+2 | 9 | 1 → 0 |
| and | T+3 | 10 | 0 → 1 |
| returnNand | T+9 | 8 | 1 → 0 |
| returnAnd | T+10 | 9 | 0 → 1 |

Each change puts the receiver into the permanent eleven-phase
invariant. No additional change is needed. At each U = T+11+11j
the whole active queue is **11**, then **10** at U+1 and **011**
at U+2. All alarms stay dark. To test the generated pair, lower
only site 8 at any one such U. The active queues are then **01,
1, 11, 1, 0, ε** at offsets 0, 1, 2, 11, 12 and 13 respectively.
The first alarm since initialization occurs at U+13.

For **nand**, the phase-2 lookup at T+2 changes from **0** to
**011** with exactly the same head read. Both copies of the
output at T+5 change from one to zero. The **nand** and **and**
edits produce *identical entire rows* from T+3 onward. Likewise
**returnNand** and **returnAnd** give identical entire rows from
T+10 onward. In each case both neighbors of the changed cell
are high. One Rule 30 step passes the complemented value to the
site immediately east, leaving the rest of the next row unchanged.

On the live **11** orbit, raise only site 8 at T+9 from zero to
one. The generated pair disappears before its next read. The first
empty command and alarm are at T+11. The first three consecutive
highs at site 4 finish at T+24 and the first simultaneous **0011**
at sites −2 through 1 occurs at T+28. The opposite changes thus
act at exactly the same stationary site at the same phase.

## Detector and proof

Include one extra simultaneous word in the old alarm. Fire if
any of the following holds, reading simultaneous words west to east.

* Site 4 has been high on three consecutive ticks ending now.
* Sites 5 through 10 read **111011** one tick ago.
* Sites 6 through 11 read **010000** now.
* Sites 7 through 11 read **10011** now.

This uses the same sites 4 through 11 and three memory bits.
The extra word catches a second representation of an empty
return. On n=0 with the reverse change the earlier alarm first
fires at T+16, five ticks late. The extra test fires at T+11.
On unedited 00, 01, 10 and 11 the first dates remain T+2,
T+13, T+11 and never, respectively.

The reverse change needs an exclusion at the instant of the
edit. For an arbitrary receiver in phase 7, the proof applies
when the eight bits starting at site 6, packed with site 6
least significant, differ from 219. The incoming wire carries
an eight-site invariant with 26 phases. A finite light-cone
check from its contact proves the exclusion at T+9 for every n.
The reverse result here concerns that first return. It does
not assume the exclusion on later returns. The generated
first-item change at U works for every lap.

The [Octet gates](../../forward_loom/octet_gates/README.md) have a long gap
between operands. The [Sound Clash](../../compass_bell_seven_sound/clash/README.md)
tests a growing population. Here two independent input pins
feed a stationary gate and a recurring pair. The natural orbits
require no edits. The separate interventions test causal
dependence. No external changes implement the ordinary tag
program. The free tape is still two bits after a rigid prefix,
and at most three items are active after T. This leaves arbitrary
tag tapes and unbounded writable storage open.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagNandVetoExact
python3 -m research compass_growth_counter_race_pair_tag_nand_veto 0 10 --pin nand --laps 100
python3 -m research compass_growth_counter_race_pair_tag_nand_veto 0 10 --pin returnNand --drop 100
python3 -m research compass_growth_counter_race_pair_tag_nand_veto 0 11 --pin returnNand
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_nand_veto.py'
```

The replay samples ordinary Rule 30 light cones, then compares
decoded tapes with the table and any stated interventions.
The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagNandVetoExact.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Nand.Veto`.

| Theorems | Result |
|---|---|
| `moving`, `entrance`, `good_front`, `first_pins` | Incoming wire, exclusion and literal second bit |
| `traces`, `replace_inputs`, `decision` | Raw logic and substitutions |
| `route`, `links`, `equal_future`, `output_change` | Causal handoff and both output copies |
| `latch`, `on`, `rearm`, `after_latch` | Five permanent vetoes and any later generated-pair test |
| `release`, `off`, `two_way` | Reversed change, single-column and spatial first times |
| `plain`, `running`, `canceled`, `contrast` | Exact common detector from tick zero |
