# From a generated sign to arbitrary-width arithmetic

Two independent binary words can be added by six ordinary Rule 30 ticks
per digit. The optional first carry comes from a [generated sign](spindle_axle_dial_meter_west_three.md)
on that same run. Every sum digit appears at a known cell. Altering only
that generated cell changes a later carry in precisely the cases in which
the current operand bits differ. The [conditional program](spindle_axle_dial_meter_west_loop.md)
uses a related circuit for many successive operations.

## Try a two-register transfer

Build `orbit_fast` for fast replay and `hidden_tile_pin` for the linked
examples. The runner chooses a supported vector implementation.

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_adder 7 12 5 --transfer 4
python -m research.track.spool.spindle_axle_dial_meter_west_adder 7 0 5 --transfer 4
python -m research.track.spool.spindle_axle_dial_meter_west_adder 4 11 9
python -m research.track.spool.spindle_axle_dial_meter_west_adder 4 11 9 --linked 00000 1 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_adder 4 11 9 --linked 00100 1 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_adder 4 11 9 --linked 00100 1 --crop --flip source
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_adder
```

With `--transfer 4` the low four bits hold A and the next three bits hold B.
The first four operand pairs feed A and 1111 to the adder. The remaining
pairs feed B and 000. The carry at tick 24 is the physically generated
predicate A > 0. It supplies the conditional increment for B.

| A | B | Low result | Carry into B | High result | Whole result |
|---:|---:|---:|---:|---:|---:|
| 12 | 5 | 11 | 1 | 6 | 107 |
| 0 | 5 | 15 | 0 | 5 | 95 |

The zero case wraps to 15 as an underflow marker. The high result
includes its overflow digit. This single transfer has no return path
from the output words to another execution of the same transfer.

## Follow a carry

At absolute time t, ray i is physical site i − t. Read little-endian
operand bits A and D. Each command digit encodes rays −1 and 0 as
x(−1) + 2x(0). For each input pair supply the six digits

```text
2(1−A)   0   2(1−D)   3   2   3
```

The initial live cells on rays 1 through 4 are 000C. At time t+4 the
cell on ray 4 is S = A XOR D XOR C. At t+6 the four cells are 000C′,
where C′ is the majority of A, D and C. The same rule now accepts
the next input pair without resetting any cells by hand.

| A,D | S | C′ after the last two ticks |
|---|---|---|
| 0,0 | C | 0 |
| 0,1 or 1,0 | 1−C | 1−S |
| 1,1 | C | 1 |

The last column remains valid if S is replaced by a different bit in a
separate experimental run. The argument `--flip 0` flips the generated
least significant digit immediately after recording its original value.
An arbitrary run of subsequent unequal pairs propagates the changed
carry. Ordinary runs have no such edits.

The plain 11+9 example gives 20. The linked examples give 21, 20 and 21
in order. Here the chosen source mark is at tick 55, site −25386.
Its negation reaches ray 4 at tick 53484, when the addition begins.
The last example changes just the earlier mark in a diagnostic run.
The small inputs are demonstrations of the common interface. In Lean,
`Adder.Fixed.first` connects the fixed eight-rule source to the
predicate that the first projected controller step begins with
`Forecast.finalLetter`. This is a bounded projection of a controller,
not a decision that the underlying computation eventually halts.

## Memory and cost

For W digits the compact row has a patch of 216W+1 cells, a fixed
36-site western period and zero eastern background. Each operand bit
chooses one local pulse independently. Producing the initial row from
these pulses by backward substitution uses O(W²) time and O(W) space.
An operand bit can affect many cells of the encoded initial row. No
sum or carry is required by the loader. The physical computation takes
6W ticks and the reader samples 4W+1 single cells to show operands,
carries and sum. The linked variant also pays for source preparation
and the sign delay. Its `--crop` option retains the exact needed cone.

There is another useful view of the compact board. At every tick u,
the interval [u−12W,u] distinguishes **all** 4^W choices of operand
pairs. In this right-moving frame Rule 30 is triangular, with the
current bit XORed with a function of two bits to its east. Its inverse
recovers the original window. Successive bits can at most double the
period from the sealed, blank eastern end. At every multiple of
4096^W ticks the window has returned and the entire input and addition
recur, translated by that amount. Many rows return earlier.
Try `1 1 0 --after 4096` for a one-bit return.

The bound is polynomial in n for W = O(log n). This is a repeatable
read of the original words. It does not give an operation that replaces
the stored operands by the computed sum.

## Lean entry points

All modules have the prefix `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdder`.

| Module suffix | What to inspect |
|---|---|
| Empty, `Run` | `table`, `Machine.inputs`, `Machine.add`, `Machine.overflow` |
| `Cause` | `Machine.effect`, `Machine.ripple` |
| `Memory`, `Separate` | `separate`, `reissue`, `returnBudget` |
| `Twin`, `TwinCause` | `Twin.transfer`, generated carry interventions |
| `Source`, `Fixed` | `Live.flip`, `Fixed.first` |
