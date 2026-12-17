# A generated three-cell return in fourteen ticks

Three physical inputs are enough to compute a Rule 110 result, generate
both other inputs and repeat indefinitely. The first register can be
loaded directly or generated from five letters as the three neighboring
Rule 110 results. In the latter case the first answer is the central
cell of the second Rule 110 update.

The [five-tick chain](../chain/README.md) supplies two fresh input
digits per visit. The new return computes **all three digits internally**.
It retains two bits of information after the first visit. The transition
uses Rule 110 for one output. The other two follow different formulas,
so this does not iterate whole Rule 110 rows.

## One visit

With logical input A,B,C at origin J, put C, NOT B, NOT A at J through
J+2, respectively. Read R as Rule 110. Place the 22-bit command
4190583 at J−22 through J−1, low bit first. Fourteen ticks later
the new origin is J−8 and the same three-cell encoding holds

```text
A' = NOT R(A,B,C)
B' = (NOT B) OR C
C' = A AND B AND (NOT C)
```

The physical site J−6 therefore gives R(A,B,C) directly. The motion
continues under the same command. All eight input triples enter the
following cycle in one step.

```text
000 → 110 → 001 → 010 → 000
```

From any of these four states a second command, 599136, replaces A by
NOT A in the formula for C' only. It acts as the two exchanges
`000 ↔ 110` and `001 ↔ 010`. Any stream of the two commands preserves
all four distinct states. Either choice always gives R on the physical
answer site. No choices are read from an external driver during the run.

The first command accepts arbitrary simultaneous replacements of the
three input sites. A diagnostic can assign any initial triple, leaving
the subsequent program unchanged. At later visits both commands accept
all four recurrent triples. In fixed mode every visit accepts all eight.

## Preparation and scope

The direct program uses 22 western cells per visit. An independent
profile check closes the constant-command western tape with a 2,430-cell
prefix and period 9,346, common to all eight triples.

For five source letters A through E, the [generated start](../contact/README.md)
is modified after the ninth Holly map. The choice of recoding table
and 25-site exit uses only D and E.

| D and E | Tenth table | Exit |
| --- | --- | --- |
| Equal | `00765043` | `0x2facb` |
| Distinct | `05070004` | `0x2cd72` |

The generated register holds R(A,B,C), R(B,C,D), R(C,D,E) at tick
103,081 and site −47,572. At visit k the time is 103,081 + 14k and
the origin is −47,572 − 8k. The initial station has arbitrary time to
run. The number of visits is absent from the infinite construction.
The theorem for eventually periodic commands yields an eventually
periodic west. The east is zero. A mode stream chosen at installation
can select a different permutation on each visit.

## Verification

- [Register](../../../Rule30/MovingReelRegister.lean) proves both scalar commands
  and the protection of future program cells.
- [Drive](../../../Rule30/MovingReelDrive.lean) proves arbitrary iteration,
  replacements, an exact answer site and the four-state invariant.
- [Reload](../../../Rule30/MovingReelReload.lean) and [Loop](../../../Rule30/MovingReelLoop.lean)
  prove the initial physical generation and the new orbit coordinates.
- [Stocked](../../../Rule30/MovingReelStocked.lean) proves eventual periodicity
  and exact four-step recurrence in the default mode.

```sh
lake build Rule30.MovingReelStocked
make orbit_fast preload_fast
python3 -m research moving_reel_loop 000
python3 -m research moving_reel_loop 10101 --modes 01001111
python3 -m research moving_reel_loop 00010 --assign 111
python3 -m unittest discover -s tests -p 'test_moving_reel_loop.py'
```

The three-letter replay uses the periodic profile. The five-letter
replay loads the finite prefix required for the supplied mode word.
Both compare every command, full register and answer with the scalar
transition. Replacements are diagnostic interventions.
