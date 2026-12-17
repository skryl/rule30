# Stored targets without a last record

Pick any nonempty cycle of control and target pairs `bd`. One Rule 30
row now performs the [stored-target transfer](../packet_target/README.md) every
330 ticks, forever. Its right tail is blank. Its left tail is periodic.
The same two tails work for either initial operand. Changing that
operand changes only the cell at −2.

The controller has **one running bit**. At stage k its bit x and a
control b update an old target d to `d XOR (x AND b)`. The target
supplies the next operand. Replacing just the new site in a comparison
run changes every future operand and written target when all remaining
controls are 1. A control of 0 resets the operand to the stored target.

## Run it

```sh
python -m research packet_supply 111010 --count 10 --initial 1
python -m research packet_supply 111010 --count 10 --initial 1 --change 4 0
python -m unittest discover -s tests -p test_packet_supply.py
```

The example repeats the records 11, 10, 10. Every third target flips
the incoming operand. With `--change 4 0` the site written at tick 1632
is replaced with zero. The next operand at tick 1650 becomes zero.
The comparison and ordinary target sequences stay complementary.

The count specifies how many records to display. Increasing it extends
the same initial row farther left. No operation changes the ordinary
row after initialization except the Rule 30 update.

## The actual cells

The prepared row starts two ticks into the diagonal construction. At
stage k let `t = 330k` and `j = −2 − 152k`.

| Tick | Site | Raw bit |
|---|---|---|
| t | j | Input x |
| t + 70 | j − 71 | Complement of b |
| t + 228 | j − 228 | Stored d |
| t + 311 | j − 145 | The same d before writing |
| t + 312 | j − 144 | Written target z |
| t + 330 | j − 152 | Next input z |

All three target observations have the same site minus tick. For
any single target change in the initial program, the entire physical
rows at t + 311 agree except for that one target. For a single-site
replacement at t + 312, the next input 18 ticks later equals the
replacement, and every subsequent stage follows the same program.

## Why an infinite program gives periodic physical tails

Each additional record fixes 241 more diagonal digits, independently
of the later continuation. The resulting infinite diagonal is
well-defined for every infinite sequence of pairs. A periodic sequence
of m records gives a stronger property of the physical row r. Write
H for one Rule 30 update in coordinates moving right one cell per tick.

```text
H^(330m)(r)[i] = r[i+482m]    whenever i ≤ −4−482m
```

At the next copy of the cycle the active operand may have changed.
Stepping inward by one pair in the inverse diagonal removes that
operand. All the remaining diagonal data agree. The physical
half-row equality follows by inverting this common diagonal.

For any t, the bit H^t(r)[i] equals r[i] XOR a function of the
following 2t bits. The displayed equality therefore determines each
new bit of r from the 660m bits to its right. At most 2^(660m)
different windows can appear before repetition forces a spatial
cycle. This is an existence bound on the sum of transient length and
period beyond the displayed cut. No short period is assumed.

The replay uses the translated equality directly. It builds one
cycle of the row by inverse scans, then maintains two columns of
330m time samples and a queue of 482m initial bits. This reconstructs
as many further bits as needed without searching for a period. The
subsequent computation is direct Rule 30 evolution.

The same theorem allows k arbitrary records followed by a cycle.
Then the window size is 660(k+m). The periodic left tail proved here
can depend on both the cycle and the prefix. This program has a
predetermined sequence of controls and stored targets. It provides
neither a head that can return to an earlier target nor a general
tape machine.

## Lean

Import `Rule30.PacketSupplyLoad`. The results are in
`Rule30.Diagonal.Packets.Supply`, except the spatial closing
principle in the sibling namespace `Spatial`.

| Module | Result |
|---|---|
| [PacketSupply](../../../Rule30/PacketSupply.lean) | Convergence and the exact infinite record equation |
| [PacketSupplyRun](../../../Rule30/PacketSupplyRun.lean) | An active stage at every index on the same orbit |
| [PacketSpatial](../../../Rule30/PacketSpatial.lean) | Translated return implies eventual spatial periodicity |
| [PacketSupplyPeriod](../../../Rule30/PacketSupplyPeriod.lean) | The return, both periodicity bounds and one-cell input substitution |
| [PacketSupplyFlow](../../../Rule30/PacketSupplyFlow.lean) | The infinite continuation after a change |
| [PacketSupplyRead](../../../Rule30/PacketSupplyRead.lean) | Six physical observations and the complementary comparison run |
| [PacketSupplyLoad](../../../Rule30/PacketSupplyLoad.lean) | Initial program changes localize to one cell before writing |
