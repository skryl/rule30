# Two shuttle branches return to the same gate

The [2,270-tick shuttle](../shuttle/README.md) takes four independent inputs
P, Q, A and B. It computes C = NOR(P,Q), stores C, then uses C to select
one of two sources separated by **855 ticks**. Both branches write the
selected value V at **site 29 on tick 3,037**. The same detector reads V,
the same cell stores V for the next round, and V determines whether
another gate is sensitive to its operand.

This routing uses the ordinary orbit. The choice already made by the
shuttle can also be changed in a diagnostic run by replacing one cell.

## Reading the two branches

The left controller is shared by all sixteen inputs. The initial data
word starts at site 1, with its low bit first. XOR together 1134980
and the four contributions 394573·P, 1572864·Q, 28672·A and 2096·B.
The four masks are disjoint. Sites 1, 20, 14 and 5 hold P, Q, A and B.
Sites above 21 start blank.

| Tick | Common signal or event |
| ---: | --- |
| 302 and 324 | P at site 15 and then back at site 1 |
| 766 | Sites 29 and 30 contain P and (NOT P) AND Q |
| 767 and 811 | C at site 29 and then back at site 1 |
| 1,393 | Site 43 holds C. A and B occur at sites 1,408 and 1,074. All sixteen rows agree at every site through 42. |
| 1,459 and 2,181 | C at site 1 and then at site 57 |

If C is zero, site 58 at tick 2,181 holds A. The next NOR emits
NOT A. The subsequent NOR at tick 3,036 uses NOT A and zero, giving A.
If C is one, the first NOR necessarily emits zero. The second uses zero
and NOT B, which occurs at site 30 at tick 3,036. Its output is B.

| Tick | Site | Value |
| ---: | ---: | --- |
| 3,037 | 29 | V = A if C is zero, B if C is one |
| 3,081 | 1 | V under the same detector as at tick 811 |
| 3,663 | 43 | V on the next storage cycle |
| 3,729 | 1 | V reloaded |
| 4,451 | 57 | V controls sensitivity to site 58 |

For either requested bit r the detector at the 811 phase fires before
tick 4,540 exactly at 811 if C equals r and at 3,081 if V equals r.

## Replay and independent checks

```sh
python3 -m research quad_shuttle_join 0010
python3 -m research quad_shuttle_join 0010 --record 0
python3 -m research quad_shuttle_join 0010 --record 0 --source 1
python3 -m research quad_shuttle_join --check
python3 -m unittest discover -s tests -p test_quad_funnel.py
```

The first command runs unmodified Rule 30. The second sets the
selector record at tick 1,393. The third also sets the chosen source
at tick 2,181 or 3,036. A logical one in the late source is encoded
by a physical zero. The 144 replays include every input and every
combination of these options. The unit tests also use the independent
native light-cone runner on the unmodified orbits and single flips.

## Lean

Import `Rule30.Quad.ShuttleCommon`. The theorems are in
`Rule30.Quad.Shuttle.Join`.

| Module | Results |
| --- | --- |
| [ShuttleJoin](../../../Rule30/Quad/ShuttleJoin.lean) | `launch`, `reset`, `select` and `autonomous` establish the four fields, reset, one-cell choice and ordinary route. |
| [ShuttleBranch](../../../Rule30/Quad/ShuttleBranch.lean) | `Source`, `sourceA`, `sourceB` and `sourceResult` identify both physical sources and test each output value. |
| [ShuttleCommon](../../../Rule30/Quad/ShuttleCommon.lean) | `Route.deliver`, `common` and `report` give the shared continuation and exact first two detector readings. |

The shuttle continues to execute after these observations. The proof
identifies the original A and B at the first selected return. The
[368-tick funnel](../funnel/README.md) separately obtains two consecutive
accesses to one encoded pair and proves exact preservation of every
earlier register.
