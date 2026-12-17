# A four-state return to the same sites

Read sites **4 and 7** after every **194,945** ordinary Rule 30
ticks. They give the two bits of a register. Each turn can apply
any of the 256 functions from two bits to two bits. The answer is
the register for the next turn on the same trajectory. The sites,
duration and packet format stay fixed.

This timing is an external way to read a stored result. A clocked
read every 194,945 ticks alone would not prove an intrinsic halt
alarm.

## One turn

Take the input pair (a,b). The [Twig circuit](../twig/README.md)
runs with the identity map through its first 23,509 ticks. Its
internal Queue program starts on a singleton. An occupied writer
appends a one, which the marked phase consumes after 98 ticks.
An unoccupied writer reaches an empty queue after six ticks.

| Tick within turn | Site | What to read |
| ---: | ---: | --- |
| 0 | 4, 7 | Two input bits |
| 15,977 | −15,216 | Writer |
| 16,075 | −15,123 | Generated child on one, idle on zero |
| 23,509 | −15,972, −15,969 | Pair after the trip west |
| 194,945 | 4, 7 | Two output bits |

The old construction moved west by 15,976 cells on each repetition.
[The return](../../../Rule30/HiddenTileIvyMotion.lean) moves east by exactly
that displacement. It preserves four distinct packet phases. A
242-cell receiver and the same two commands distinguish the four
inputs. The programmable function is applied on the way home.

The causal check works on a separate copy. On an occupied input
flip just the writer or just its generated child. The output is then
the function of (0,b). The rest of the program is still aligned.
This check needs no edits on the ordinary run.

## Which programs fit?

The full western half-line can encode an arbitrary stream of
instructions. For any **ultimately periodic** instruction stream
there is a finite patch, one periodic western background and
a blank eastern background. These backgrounds are shared by all
four input states for that stream. Changing the stream can change
the western background. The existence bound on its period is huge.

For example, repeating the map 00 → 01 → 10 → 11 → 00 gives a
two-bit counter with the original value back in place every 779,780
ticks. A finite prefix of other gates can precede that loop.
There are only four register states. The instruction stream comes
from the initial row. This does not yet implement an unbounded tape.

## Lean

```sh
lake build Rule30.HiddenTileIvyPeriod
```

In `Rule30.HiddenTile.Ivy` the proofs are split by task.

* [Home.output and Home.edited](../../../Rule30/HiddenTileIvyHome.lean)
  prove a complete turn, including the two causal tests.
* [Aligned.after and Aligned.stored](../../../Rule30/HiddenTileIvySupply.lean)
  iterate the same orbit for every natural turn count. The
  calculation of the next two bits uses no evolving boundary.
* [recurring](../../../Rule30/HiddenTileIvyPeriod.lean) supplies fixed
  exteriors for each ultimately periodic control stream. The
  first two input bits initialize the register. Missing bits default
  to zero.
